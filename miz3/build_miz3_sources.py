#!/usr/bin/env python3
"""Replace checked HOL Light proof bodies at parser-reported byte offsets."""
import argparse
from bisect import bisect_left
from collections import defaultdict
import csv
import errno
import gzip
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from zipfile import ZipFile, ZIP_DEFLATED
from run_hol_miz3 import session, ml_string


RETAINED_TACTIC_SUFFIX = b'\n  |> (fun (_:tactic) -> (Miz3_inline.tactic'
RETAINED_TACTIC_PROVER = b'(fun (goal, (_:tactic)) -> Miz3_inline.prove'


def key(i):
    return hashlib.md5(i.encode()).hexdigest()


def invented_type_key(sequent):
    """Canonicalize HOL's numbered type variables in its length-delimited sequent encoding."""
    names = {}
    out = bytearray()
    pos = 0
    while pos < len(sequent):
        tag = sequent[pos:pos + 1]
        pos += 1
        out.extend(tag)
        if tag in (b'a', b'l', b'[', b']', b'\n'):
            continue
        if tag not in (b'v', b't', b'f', b'c', b'b'):
            raise ValueError('Unexpected tag in HOL sequent')
        colon = sequent.index(b':', pos)
        size = sequent[pos:colon]
        if not size.isdigit():
            raise ValueError('Invalid HOL atom length')
        pos = colon + 1 + int(size)
        if pos > len(sequent):
            raise ValueError('Truncated HOL sequent')
        name = sequent[colon + 1:pos]
        if tag == b'v' and re.fullmatch(rb'\?[0-9]+', name):
            if name not in names:
                names[name] = b'?' + str(len(names)).encode()
            name = names[name]
        out.extend(str(len(name)).encode() + b':' + name)
    return bytes(out)


def same_sequent_up_to_invented_types(left, right):
    """Allow only bijective renumbering of generated type variables in closed sequents."""
    return left == right or (b'\n' not in left and b'\n' not in right and
                             invented_type_key(left) == invented_type_key(right))


def read_corpus(path, proofs, origin=None):
    if path.is_dir() and (path/'archives').is_dir():
        for archive in sorted((path/'archives').glob('*.zip')):
            read_corpus(archive,proofs,path.name+'/'+archive.name)
        return
    if path.is_dir():
        if not (path/'disk.tsv').is_file(): return
        if (path/'sealed-run.zip').is_file():
            with ZipFile(path/'sealed-run.zip') as archive:
                accept_scope(archive.read, '', proofs, path.name)
            return
        read=lambda name: (path/name).read_bytes()
        accept_scope(read, '', proofs, str(path.name))
    else:
        with ZipFile(path) as z:
            for name in z.NameToInfo:
                if name.endswith('proofs/checked.tsv'):
                    prefix=name.removesuffix('proofs/checked.tsv')
                    if prefix+'disk.tsv' in z.NameToInfo:
                        accept_scope(z.read,prefix,proofs,(origin or path.name)+'/'+prefix)


def read_source_proofs(path, proofs, files):
    """Keep the exact checked renderings chosen for previously published source positions."""
    with ZipFile(path) as archive:
        rows = csv.DictReader(archive.read('source-proofs.tsv').decode().splitlines(), delimiter='\t')
        scopes = defaultdict(list)
        for row in rows:
            selector = row['selector']
            if selector.split(':', 2)[1] not in files:
                continue
            stem = 'proofs/' + key(selector) + '.miz'
            if not row['proof'].endswith(stem):
                raise ValueError(f'Unexpected archived proof name for {selector}')
            scopes[row['proof'].removesuffix(stem)].append(row)
        for prefix, selected in scopes.items():
            archived = {}
            accept_scope(archive.read, prefix, archived, path.name + '/' + prefix)
            for row in selected:
                selector = row['selector']
                proof = archived.get(selector)
                if (not proof or hashlib.sha256(proof[0]).hexdigest() != row['proof_sha256'] or
                        hashlib.sha256(proof[1]).hexdigest() != row['sequent_sha256']):
                    raise ValueError(f'Published proof digest or receipt differs for {selector}')
                proofs[selector] = proof


def printed_module_values(read, prefix):
    """Read module-local HOL terms, conversions and theorem rules from the original OCaml signatures."""
    try:
        data=read(prefix+'original.log')
    except (FileNotFoundError,KeyError):
        try:data=gzip.decompress(read(prefix+'original.log.gz'))
        except (FileNotFoundError,KeyError):return {}
    modules=[]
    signatures={}
    values={}
    kinds={'term':'terms','int -> thm -> thm':'indexed_rules','thm -> thm':'rules',
           'term -> thm':'conversions','conv':'conversions','term array':'term_arrays','thm array':'fact_arrays'}
    value_line=r"( *)val ([A-Za-z_][A-Za-z_0-9']*) : ("+'|'.join(map(re.escape,kinds))+r")"
    for line in data.decode(errors='replace').splitlines():
        header=re.fullmatch(r"( *)module (type )?([A-Z][A-Za-z_0-9']*) (?:=|:)",line)
        if header:
            indent=len(header[1])
            while modules and modules[-1][0]>=indent:modules.pop()
            name='.'.join([m[1] for m in modules]+[header[3]])
            table=signatures.setdefault(name,{}) if header[2] else None
            if table is not None:table.clear()
            modules.append((indent,header[3],table))
        elif modules and line.strip()=='end' and len(line)-len(line.lstrip())<=modules[-1][0]+2:
            modules.pop()
        elif modules and (value:=re.fullmatch(value_line,line)):
            indent,_,table=modules[-1]
            if len(value[1])!=indent+4:continue
            if table is not None:table[value[2]]=kinds[value[3]]
            else:values['.'.join([m[1] for m in modules]+[value[2]])]=kinds[value[3]]
        elif alias:=re.fullmatch(r"( *)module ([A-Z][A-Za-z_0-9']*) : ([A-Z][A-Za-z_0-9'.]*)",line):
            scope=[m[1] for m in modules if m[0]<len(alias[1])]
            for width in range(len(scope),-1,-1):
                table=signatures.get('.'.join(scope[:width]+[alias[3]]))
                if table is not None:
                    values.update({'.'.join(scope+[alias[2],name]):kind for name,kind in table.items()})
                    break
    return values


def accept_scope(read, prefix, proofs, origin):
    disk=dict(row.split('\t',1) for row in read(prefix+'disk.tsv').decode().splitlines())
    # The observer identifies which component actually declared a constant.
    # This also recognizes a defining call under a source-local OCaml let.
    try:
        results=read(prefix+'proofs/results.tsv').decode().splitlines()
    except (FileNotFoundError,KeyError):
        results=[]  # Early standalone bundles carry the successful rows only.
    declared_pairs=frozenset(r[0] for line in results if len(r:=line.split('\t'))>=3
                            and r[1]=='declaration' and r[2] in {
                                'OBJECTIFY/new_definition','OBJECTIFY_RTC/new_definition',
                                'OBJECTIFY_RTCP/new_definition'})
    module_theorem_positions=defaultdict(set)
    for line in results:
        ident,status,*_=line.split('\t')
        if status=='declaration':
            path,ln,col,name,_=ident.removeprefix('@binding:').rsplit(':',4)
            if '.' in name:
                module_theorem_positions[path].add((int(ln),int(col),name))
    # An earlier theorem can still be used by a rewritten proof when its
    # own original OCaml proof remains in place. The stock observer records
    # the exact binding position and sequent before any conversion is tried.
    try:
        inventory=read(prefix+'inventory.tsv').decode().splitlines()
    except (FileNotFoundError,KeyError):
        inventory=()
    for line in inventory:
        ident,_,digest=line.partition('\t')
        if not ident.startswith('@binding:') or not re.fullmatch('[0-9a-f]{32}',digest):
            continue
        path,ln,col,name,_=ident[9:].rsplit(':',4)
        if '.' in name:
            module_theorem_positions[path].add((int(ln),int(col),name))
    module_theorem_positions={path:frozenset(rows) for path,rows in module_theorem_positions.items()}
    typed_values=None
    module_theorems={r.split('\t',1)[0].rsplit(':',2)[-2] for r in results}
    for line in read(prefix+'proofs/checked.tsv').decode().splitlines():
        ident,state,detail,deps=line.split('\t')
        if state!='checked' or disk.get(ident)!='checked': continue
        base=prefix+'proofs/'+key(ident)
        text,seq=read(base+'.miz'),read(base+'.sequent')
        flags=detail.split(',')
        rule=read(base+'.rule').decode().strip() if 'UNDISCH' in flags else ''
        if rule:
            count=seq.count(b'\n')
            expected='UNDISCH' if count==1 else f'UNDISCH {count}'
            if count==0 or rule!=expected:raise ValueError(('inconsistent source sequent rule',rule,count))
        old=proofs.get(ident)
        if old == ():
            continue
        variants = old[5] if old else frozenset()
        if old and old[1] != seq:
            if rule or old[4] or not same_sequent_up_to_invented_types(old[1], seq):
                proofs[ident]=()
                continue
            variants = variants.union(hashlib.sha256(s).hexdigest() for s in (old[1], seq))
        presentation=next((f for f in flags if f.startswith('readable-')), None)
        if 'upstream-miz3' in flags:
            presentation='upstream-miz3'
        # Prefer an independently reread structured version of the same
        # sequent. Retain the original native quotations ahead of generated ones.
        old_presentation=old[7] if old and len(old)>7 else None
        prefer=(old is None or
                (presentation=='upstream-miz3' and old_presentation!='upstream-miz3') or
                (old_presentation!='upstream-miz3' and
                 (presentation is not None or
                  (old_presentation is None and 'source-and-reader-grammar' in flags))))
        if prefer:
            enclosing=ident.rsplit(':',2)[-2].rpartition('.')[0]
            local_values={}
            if enclosing and enclosing.encode()+b'.' in text:
                mentioned={s.decode() for s in re.findall(rb"(?<![A-Za-z_0-9'.])"+re.escape(enclosing.encode())+
                           rb"\.[A-Za-z_][A-Za-z_0-9']*(?![A-Za-z_0-9'.])",text)}
                if mentioned-module_theorems:
                    if typed_values is None:typed_values=printed_module_values(read,prefix)
                    local_values={name:typed_values[name] for name in mentioned if name in typed_values}
            proofs[ident]=(text,seq,origin,tuple(filter(None,deps.split('|'))),rule,variants,
                           'upstream-miz3' in flags,presentation,declared_pairs,
                           module_theorem_positions.get(ident.split(':',2)[1],frozenset()),local_values)
        elif variants != old[5]:
            proofs[ident]=old[:5]+(variants,)+old[6:]


def literal(text):
    tag=b'miz'
    while b'|'+tag+b'}' in text: tag+=b'z'
    return b'{'+tag+b'|'+text+b'|'+tag+b'}'

def proof_constructor(source, start, stop):
    # The HOL AST has identified a direct (optionally timed) call. Locate
    # its identifier without disturbing intervening comments or parentheses.
    i=start; depth=0
    while i<stop:
        if source[i:i+2]==b'(*': depth+=1;i+=2;continue
        if depth:
            if source[i:i+2]==b'*)': depth-=1;i+=2
            else:i+=1
        elif match:=re.match(rb'(prove_by_refinement|prove_thm|TAC_PROOF|PROVE|prove)\b',source[i:stop]):
            return i,match[1]
        elif source[i:i+4]==b'time':i+=4
        elif source[i] in b' \t\r\n()':i+=1
        else:break
    raise ValueError(('cannot locate prove identifier',start,source[start:start+48]))


def prove_head(source, start, stop):
    head,kind=proof_constructor(source,start,stop)
    if kind!=b'prove':
        raise ValueError('Expected a literal prove call in the syntax inventory')
    return head


def derived_statement(expression):
    """Reconstruct a term from the earlier theorem and the source's named rules."""
    name = rb"[A-Za-z_][A-Za-z_0-9']*(?:\.[A-Za-z_][A-Za-z_0-9']*)*"
    alias = re.fullmatch(rb"\s*(" + name + rb")\s*", expression)
    if alias:
        return b'concl ' + alias[1]

    match = re.fullmatch(rb"\s*CONJUNCT([12])\s+(" + name + rb")\s*", expression)
    if match:
        projection = b'fst' if match[1] == b'1' else b'snd'
        return projection + b' (dest_conj (concl ' + match[2] + b'))'

    # REWRITE_RULE is CONV_RULE (REWRITE_CONV rules). Reconstruct just
    # the target term with the source's instance of the earlier theorem.
    rules = rb"\[\s*(?:" + name + rb"(?:\s*;\s*" + name + rb")*\s*;?\s*)?\]"
    match = re.fullmatch(rb"\s*REWRITE_RULE\s*(" + rules + rb")\s*(" + name + rb")\s*", expression)
    if match:
        return b'rhs (concl (REWRITE_CONV ' + match[1] + b' (concl ' + match[2] + b')))'
    return None


def statement_prefix(proof):
    text,sequent,_,_,_,variants,native,presentation=proof[:8]
    if native or variants or not (presentation or '').startswith('readable-'):
        return b''
    # A fresh execution can rename automatically invented type variables.
    # Preserve the standalone header used to recover their original identities.
    if re.search(rb'v[0-9]+:\?[0-9]+',sequent):return b''
    start=text.find(b'\nproof\n')
    if start>=0:return text[:start+1]
    if presentation=='readable-direct':
        # The complete canonical text stays in the companion corpus. Keep
        # only an unambiguous by-clause at the original HOL quotation.
        # The native reader checks the actual clause against that quotation.
        delimiters=list(re.finditer(rb'\s+(?=by\s)',text))
        if len(delimiters)==1:return text[:delimiters[0].end()]
    return b''


def module_fact_arguments(ident, text, positions, values=()):
    _,ln,col,name,_=ident.rsplit(':',4)
    module,_,_=name.rpartition('.')
    if not module:
        return b''
    # Capture only earlier observed theorem values in this enclosing module.
    # The native reader resolves identifiers in OCaml expressions at check time.
    names=set(re.findall(rb"(?<![A-Za-z_0-9'.])"+re.escape(module.encode())+
                         rb"\.([A-Za-z_][A-Za-z_0-9']*)(?![A-Za-z_0-9'.])",text))
    groups={label:[] for label in ('facts','conversions','terms','rules','indexed_rules','term_arrays','fact_arrays')}
    for local in sorted(names):
        full=module+'.'+local.decode()
        history=positions.get(full,[])
        previous=bisect_left(history,(int(ln),int(col)))-1
        if previous<0:continue
        if history[previous][2]:
            label='facts'
        elif isinstance(values,dict):
            label=values.get(full)
        else:
            label='conversions' if full in values else None
        if label:
            groups[label].append(json.dumps(full).encode()+b','+local)
    return b''.join(b' ~'+label.encode()+b':['+b'; '.join(items)+b']'
                    for label,items in groups.items() if items)


def generate(root,out,spans,proofs,*,previous_tree=None,stated_files=(),stated_selectors=(),
             retained_tactic_selectors=(),
             min_free_bytes=0,source_files=None):
    byfile=defaultdict(dict)
    for ident,proof in proofs.items():
        path,line,column,name,occurrence=ident.removeprefix('@binding:').rsplit(':',4)
        if source_files is not None and path not in source_files:
            continue
        byfile[path].setdefault((int(line),int(column),name),[]).append(ident)
    selected_ids={i for positions in byfile.values() for ids in positions.values() for i in ids}
    groups=defaultdict(lambda:defaultdict(list))
    forwarded=defaultdict(lambda:defaultdict(list))
    tactic_tails={}
    for line in spans.read_text().splitlines():
        if line.startswith('!\ttactic-tail\t'):
            _,_,path,start,stop,first,last,sites=line.split('\t')
            tactic_tails[path,int(start),int(stop)]=(int(first),int(last),set(map(int,sites.split(','))))
            continue
        enclosing=None
        if line.startswith('!\tforwarded\t'):
            _,_,outer_start,outer_stop,line=line.split('\t',4)
            enclosing=int(outer_start),int(outer_stop)
        elif line.startswith('!\t'): continue
        path,ln,col,name,start,stop,ta,tz,shape=line.split('\t')
        if path in byfile:
            key_span=int(start),int(stop),shape
            row=int(ln),int(col),name,int(ta),int(tz)
            if enclosing is None:
                groups[path][key_span].append(row)
            else:
                if not enclosing[0] <= key_span[0] < key_span[1] <= enclosing[1]:
                    raise ValueError(f'Forwarded initializer outside its enclosing proof in {path}')
                forwarded[path][enclosing].append((key_span,row))
    maps=[]; included=set()
    repeated={}
    local_binding = re.compile(r'__miz3_local_([0-9]+)')
    for path,items in byfile.items():
        known=set(items)
        checked_locals = {int(local[1]) for (_,_,name),ids in items.items()
                          if (local:=local_binding.fullmatch(name.rsplit('.',1)[-1]))
                          and any(proofs.get(i) for i in ids)}
        groups_of_declarations={proofs[i][9] for ids in items.values() for i in ids
                                if proofs.get(i) and len(proofs[i])>9}
        for declarations in groups_of_declarations:known.update(declarations)
        module_positions=defaultdict(list)
        for variables in groups[path].values():
            for ln,col,name,_,_ in variables:
                if '.' in name:
                    module_positions[name].append((ln,col,(ln,col,name) in known))
        for history in module_positions.values():history.sort()
        def scope_arg(ident):
            proof=proofs[ident]
            return module_fact_arguments(ident,proof[0],module_positions,proof[10] if len(proof)>10 else ())
        pathdata=(root/path).read_bytes()
        original=subprocess.check_output(['git','-C',root,'show','HEAD:'+path])
        if pathdata!=original: raise ValueError(f'Original source differs from the pin: {path}')
        edits=[];prefixes={}
        candidates=defaultdict(list)
        for key_span,variables in groups[path].items():
            start,stop,_=key_span
            inner=forwarded[path].get((start,stop))
            bindings={row[:3] for row in variables}
            # Keep separately checked initializers in the enclosing expression.
            # A complete tuple replacement would remove their source positions.
            has_local=any(start<=position<stop for position in checked_locals) if inner else False
            forwards_all=inner and bindings <= {row[:3] for _,row in inner}
            if inner and (not bindings <= known or (has_local and forwards_all)):
                for span_key,row in inner:
                    candidates[span_key].append(row)
            else:
                candidates[key_span].extend(variables)
        for (start,stop,shape),variables in candidates.items():
            entries={}
            for ln,col,name,ta,tz in variables:
                ids=items.get((ln,col,name),[])
                if not ids:continue  # Validate the complete source pattern below.
                if len(ids)>1:
                    # Multiple loads of the same upstream source visit one
                    # static proof position. Preserve the first visit when
                    # every recorded kernel sequent is byte-identical.
                    ids=sorted(ids,key=lambda i:int(i.rsplit(':',1)[1]))
                    first=proofs.get(ids[0])
                    if not first or any(not proofs[i] or proofs[i][1]!=first[1] for i in ids[1:]):
                        break
                    repeated.update((i,ids[0]) for i in ids[1:])
                ident=ids[0]
                if not proofs.get(ident):break
                entries[name.rsplit('.',1)[-1]]=(ident,ta,tz)
            else:
                if '?' in shape or not entries: continue
                names=re.findall(r"[A-Za-z_][A-Za-z_0-9']*",shape)
                bound=[n for n in names if n!='_']
                # OBJECTIFY creates a new constant and returns its correctness
                # theorem. Preserve the defining call once and discard that
                # returned theorem before reading its separately checked proof.
                generator_pair=False
                if (path.startswith('Arithmetic/') and shape.startswith('(') and
                    len(names)==2 and len(bound)==2 and set(entries)=={names[1]} and
                    json.dumps(names[0]).encode() in original[start:stop]):
                    ident=entries[names[1]][0]
                    released=proofs[ident]
                    declarations=released[8] if len(released)>8 else ()
                    occurrence=ident.rsplit(':',1)[-1]
                    generator_pair=any(f'@binding:{path}:{ln}:{col}:{variable}:{occurrence}' in declarations
                                       for ln,col,variable,_,_ in variables if variable==names[0])
                    if not generator_pair:
                        generator_pair=re.match(rb'\s*OBJECTIFY(?:_RTC|_RTCP)?\b',original[start:stop]) is not None
                if generator_pair:bound=[names[1]]
                if len(bound)!=len(entries) or set(bound)!=set(entries): continue
                # A wildcard is still a position in the source list. Preserve
                # the original unused projection for this pure theorem rule.
                ignored='_' in names
                if ignored and (not shape.startswith('[') or
                                not re.match(rb'\s*CONJUNCTS\b',original[start:stop])): continue
                first=entries[bound[0]]
                direct=len(entries)==1 and first[1]>=0 and not ignored and not generator_pair
                if direct and proofs[first[0]][4] and proof_constructor(original,start,first[1])[1]==b'PROVE':
                    # This wrapper permits open sequents. Use the existing
                    # open_theorem embedding to restore every hypothesis.
                    direct=False
                tail=None
                retain_tactic=False
                if direct:
                    # Preserve the eager let initializers that this proof
                    # cites. Their checked terms are registered at the original
                    # positions before the remaining tactic is evaluated.
                    local_sites={}
                    for dep in proofs[first[0]][3]:
                        file,_,_,name,_=dep.removeprefix('@binding:').rsplit(':',4)
                        local=local_binding.fullmatch(name.rsplit('.',1)[-1])
                        if local and file==path and first[1]<=int(local[1])<first[2]:
                            local_sites[int(local[1])]=dep
                    original_tail=tactic_tails.get((path,start,stop))
                    if local_sites:
                        tail=original_tail
                        if not all(proofs.get(d) for d in local_sites.values()):
                            continue
                        if tail is None or tail[2]!=local_sites.keys():
                            head,constructor=proof_constructor(original,start,first[1])
                            if first[0] not in retained_tactic_selectors or constructor!=b'prove':
                                continue
                            # The original tactic expression registers checked eager
                            # local dependencies when it is constructed.
                            tail=None
                            retain_tactic=True
                    elif original_tail is not None and original_tail[2] & checked_locals:
                        # A separately checked initializer can be embedded even
                        # when the saved outer rendering proves its goal independently.
                        tail=original_tail
                # Direct prove calls retain their HOL quotation. The inline
                # checker instantiates the chosen proof to that exact source type.
                derived_goal=None
                if not direct and any(proofs[row[0]][5] for row in entries.values()):
                    # A theorem derived by an ML rule can have no quotation. Obtain
                    # the original type from the earlier theorem at this source
                    # position. The written Miz3 body must prove that goal.
                    if len(entries)==1 and shape==bound[0] and not proofs[first[0]][4]:
                        derived_goal=derived_statement(original[start:stop])
                    if derived_goal is None:continue
                a,b=tail[:2] if tail is not None else (first[1],first[2]) if direct else (start,stop)
                if retain_tactic:
                    a,b=head,head+len(constructor)
                if direct and tail is None and not retain_tactic:
                    head,constructor=proof_constructor(original,start,a)
                    if constructor==b'prove' and (path in stated_files or '*' in stated_files or
                                                   first[0] in stated_selectors):
                        header=statement_prefix(proofs[first[0]])
                        if header:prefixes[first[0]]=header
                def body(name):
                    ident=entries[name][0]
                    arg=json.dumps(ident).encode()
                    if direct:
                        text=proofs[ident][0][len(prefixes.get(ident,b'')):]
                        return b'('+arg+b', '+literal(text)+b')'
                    if derived_goal is not None:
                        return (b'(Miz3_inline.prove'+scope_arg(ident)+b' ('+derived_goal+b', ('+arg+b', '+
                                literal(proofs[ident][0])+b')))')
                    rule=proofs[ident][4]
                    if rule.startswith('UNDISCH '):
                        fn=b'open_theorem '+str(int(rule.split()[1])).encode()
                    else:
                        fn=b'undisch_theorem' if rule else b'native_theorem' if proofs[ident][6] else b'theorem'
                    return b'(Miz3_inline.'+fn+scope_arg(ident)+b' '+arg+b' '+literal(proofs[ident][0])+b')'
                positions=iter(range(len(names)))
                def replace_name(match):
                    name=match[0].decode()
                    slot=next(positions)
                    if name=='_':
                        return b'(List.nth ('+original[start:stop]+b') '+str(slot).encode()+b')'
                    return body(name)
                if generator_pair:
                    new=(b'(let miz3_definition,_ = '+original[start:stop]+b' in '+
                         b'(miz3_definition,'+body(bound[0])+b'))')
                else:
                    new=re.sub(rb"[A-Za-z_][A-Za-z_0-9']*",replace_name,shape.encode())
                if direct:
                    if retain_tactic:
                        new=RETAINED_TACTIC_PROVER+scope_arg(first[0])+b' (goal, '+new+b'))'
                    elif tail is not None:
                        new=b'(Miz3_inline.tactic'+scope_arg(first[0])+b' '+new+b')'
                    elif constructor==b'prove':
                        fn=b'Miz3_inline.prove_block' if first[0] in prefixes else b'Miz3_inline.prove'
                        new=fn+scope_arg(first[0])+original[head+5:a]+new
                        a=head
                    else:
                        new=b'(Miz3_inline.tactic'+scope_arg(first[0])+b' '+new+b')'
                        if constructor==b'prove_by_refinement':
                            new=b'['+new+b']'
                ids=[entries[n][0] for n in bound]
                if not 0<=start<=a<b<=stop<=len(original): raise ValueError((path,ids,a,b))
                edits.append((a,b,new,ids,(start,stop) if tail is not None or retain_tactic else None))
        if not edits: continue
        edits.sort()
        cursor=0; dest=bytearray()
        for a,b,new,ids,call in edits:
            if a<cursor: raise ValueError(('overlapping proof expressions',path,ids))
            dest.extend(original[cursor:a]); new_a=len(dest); dest.extend(new)
            for i in ids:
                maps.append(dict(selector=i,file=path,kind=('local proof' if i.rsplit(':',2)[-2].rsplit('.',1)[-1].startswith('__miz3_local_') else 'expression' if i.rsplit(':',2)[-2].startswith('__miz3_expression_') else 'binding'),original=[a,b],rewritten=[new_a,len(dest)],run=proofs[i][2],proof_sha256=hashlib.sha256(proofs[i][0]).hexdigest(),kernel_rule=proofs[i][4]))
                if call is not None:maps[-1]['literal_call']=call
                if i in prefixes:maps[-1]['standalone_prefix']=prefixes[i].decode()
                if len(proofs[i])>7 and proofs[i][7]:
                    maps[-1]['presentation']=proofs[i][7]
                if proofs[i][5]:
                    maps[-1]['observed_sequent_sha256']=sorted(proofs[i][5])
            included.update(ids); cursor=b
        dest.extend(original[cursor:])
        target=out/path; target.parent.mkdir(parents=True,exist_ok=True)
        prior=previous_tree/path if previous_tree is not None else None
        if prior is not None and prior.is_file() and not target.exists() and prior.read_bytes()==dest:
            target.hardlink_to(prior)
        else:
            if min_free_bytes and shutil.disk_usage(out).free < len(dest)+min_free_bytes:
                raise OSError(errno.ENOSPC,'Insufficient staging space above the worker reserve',str(target))
            target.write_bytes(dest)
    receipts=out/'miz3-reference';receipts.mkdir(exist_ok=True)
    (receipts/'revision.txt').write_bytes(subprocess.check_output(['git','-C',root,'rev-parse','HEAD']))
    (receipts/'correspondence.jsonl').write_text(''.join(json.dumps(r)+'\n' for r in maps))
    repeats={i:primary for i,primary in repeated.items() if primary in included}
    (receipts/'repeated-source-visits.tsv').write_text(
        'selector\toriginal_position_selector\tsequent_sha256\twritten_proof_sha256\tsame_proof_bytes\n'+
        ''.join('\t'.join([i,primary,hashlib.sha256(proofs[i][1]).hexdigest(),
                          hashlib.sha256(proofs[i][0]).hexdigest(),str(proofs[i][0]==proofs[primary][0]).lower()])+'\n'
                for i,primary in sorted(repeats.items())))
    (receipts/'unplaced.tsv').write_text(''.join(i+'\t'+(
        ('repeat visit to '+repeats[i]) if i in repeats else
        'context-dependent sequent' if not proofs[i] else 'shared or unsupported source pattern')+'\n'
        for i in sorted(selected_ids-included)))
    with ZipFile(receipts/'original-sequents.zip','w',ZIP_DEFLATED) as z:
        for i in sorted(included): z.writestr(key(i)+'.sequent',proofs[i][1])
    # A stock bootstrap can shadow early core theorems. Reconstruct just
    # the versions an extension actually cites, from their checked texts.
    ordered=[]; visiting=set(); closures={}
    def need(i):
        if i in closures:return closures[i]
        if i in visiting or not proofs.get(i):raise ValueError(('missing historical prerequisite',i))
        visiting.add(i)
        group={}
        for d in proofs[i][3]:group.update(need(d))
        visiting.remove(i);ordered.append(i)
        group[i]=None
        closures[i]=group
        return group
    dependencies=[]
    for i in sorted(included):
        if '/' in i.removeprefix('@binding:').split(':',1)[0]:
            group={}
            for d in proofs[i][3]:
                if '/' not in d.removeprefix('@binding:').split(':',1)[0]:group.update(need(d))
            if group:dependencies.append('\t'.join([i,*group])+'\n')
    directory=receipts/'prerequisites';directory.mkdir()
    for i in ordered:
        (directory/(key(i)+'.miz')).write_bytes(proofs[i][0])
        (directory/(key(i)+'.sequent')).write_bytes(proofs[i][1])
        if proofs[i][6]:(directory/(key(i)+'.native')).touch()
        if proofs[i][4]:(directory/(key(i)+'.rule')).write_text(proofs[i][4]+'\n')
    (directory/'order.txt').write_text(''.join(i+'\n' for i in ordered))
    (directory/'by-binding.tsv').write_text(''.join(dependencies))
    unmatched=len(selected_ids)-len(included)-len(repeats)
    print(f'{len(included)} embedded proofs in {len(set(r["file"] for r in maps))} files, '
          f'{len(repeats)} repeat visits and {unmatched} unmatched selectors')
    return maps


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--file',action='append',default=[],metavar='FILE',
                   help='stage and report only this original source, retaining archived prerequisites')
    p.add_argument('--stated-goals',action='append',default=[],metavar='FILE',
                   help="use the original HOL quotation as the thesis of generated proof blocks in FILE ('*' for all)")
    p.add_argument('--stated-selector',action='append',default=[],metavar='SELECTOR',
                   help='use the original HOL statement as the thesis at this binding')
    p.add_argument('--retain-original-tactic-selector',action='append',default=[],metavar='SELECTOR',
                   help='construct the original tactic to register checked eager local proof dependencies at this binding')
    p.add_argument('--root',type=Path,default=Path(__file__).resolve().parents[1]);p.add_argument('--out',type=Path,required=True)
    p.add_argument('--spans',type=Path,help='existing HOL parser offsets for this revision');p.add_argument('corpora',nargs='+',type=Path)
    a=p.parse_args();a.out.mkdir(parents=True,exist_ok=True)
    if any(a.out.iterdir()):p.error('choose an empty output directory')
    proofs={}
    for path in a.corpora:read_corpus(path,proofs)
    source_files=set(a.file) if a.file else None
    with tempfile.TemporaryDirectory(prefix='miz3-positions-') as tmp:
        spans=a.spans
        if spans is None:
            spans=Path(tmp)/'spans.tsv'
            files=sorted(source_files or {i.removeprefix('@binding:').rsplit(':',4)[0] for i in proofs})
            listing='['+';'.join(map(ml_string,files))+']'
            code=('#load "unix.cma";;\nuse_file_raise_failure := true;;\nneeds "miz3/miz3_source_spans.ml";;\n'
                  +'let () = Miz3_source_spans.write '+ml_string(a.root.resolve())+' '+listing+' '+ml_string(spans)+'; print_endline "MIZ3_SPANS_COMPLETE";;')
            session(a.root.resolve(),code,Path(tmp)/'spans.log','MIZ3_SPANS_COMPLETE')
        generate(a.root.resolve(),a.out.resolve(),spans,proofs,stated_files=set(a.stated_goals),
                 stated_selectors=set(a.stated_selector),
                 retained_tactic_selectors=set(a.retain_original_tactic_selector),
                 source_files=source_files)
