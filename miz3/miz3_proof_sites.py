"""Relate literal HOL prove calls in pinned ML to the source-replacement map."""
from bisect import bisect_right
from collections import defaultdict
from hashlib import sha256
from pathlib import Path

from build_miz3_sources import RETAINED_TACTIC_PROVER, RETAINED_TACTIC_SUFFIX, prove_head


def read_scan(path, pin):
    lines = Path(path).read_text().splitlines()
    if not lines or lines[0] != '#\t' + pin:
        raise ValueError('Proof site scan has a different HOL Light revision')
    sources, sites = {}, defaultdict(list)
    for line in lines[1:]:
        cells = line.split('\t')
        if cells[0] in ('@', '+', '!'):
            state, file, digest, *issue = cells
            if file in sources or len(issue) != int(state == '!'):
                raise ValueError('Conflicting proof site scan for ' + file)
            sources[file] = (digest, issue[0] if issue else '', 'stock OCaml parser' if state == '+' else 'HOL Light parser')
        else:
            file, first, last, owner = cells
            if file not in sources or sources[file][1]:
                raise ValueError('Proof sites without a completed parse for ' + file)
            sites[file].append((int(first), int(last), owner))
    return sources, sites


def compare_sites(file, original, rewritten, scan, sites, replacements):
    digest, issue, *method = scan
    if sha256(original).hexdigest() != digest:
        raise ValueError('Proof site scan source has changed: ' + file)
    groups = defaultdict(list)
    tails = defaultdict(list)
    direct = set()
    for row in replacements:
        span = tuple(row['original'])
        groups[span].append(row['selector'])
        if rewritten.startswith(b'Miz3_inline.prove', row['rewritten'][0]):
            direct.add(span)
        if 'literal_call' in row:
            first,last=row['literal_call']
            a,b=row['rewritten']
            replacement=rewritten[a:b]
            checked_tactic=replacement.startswith(b'(Miz3_inline.tactic')
            retained_tactic=(span[1]==span[0]+1 and
                             replacement.startswith(original[span[0]:span[1]]+RETAINED_TACTIC_SUFFIX))
            checked_prover=(original[span[0]:span[1]]==b'prove' and replacement.startswith(RETAINED_TACTIC_PROVER))
            if not (first <= span[0] < span[1] <= last and (checked_tactic or retained_tactic or checked_prover)):
                raise ValueError(f'Invalid checked tactic range at {file}:{first}')
            tails[first,last].append(row['selector'])

    spans = sorted(groups)
    starts = [a for a, _ in spans]
    positions, states = set(), []
    for first, last, owner in sorted(sites):
        if not (0 <= first < last <= len(original)) or (first, last) in positions:
            raise ValueError(f'Invalid proof site at {file}:{first}')
        positions.add((first, last))
        i = bisect_right(starts, first) - 1
        # The byte splice ends at the tactic. The parsed application usually
        # also contains a closing parenthesis, and can begin with "time".
        j = i if i >= 0 and starts[i] == first else i + 1
        candidate = spans[j] if j < len(spans) else None
        replaced_head = False
        if candidate in direct and first <= candidate[0] < candidate[1] <= last:
            try:
                replaced_head = prove_head(original, first, candidate[1]) == candidate[0]
            except ValueError:
                pass
        if (first,last) in tails:
            state = 'checked call'
            selectors = tails[first,last]
        elif replaced_head:
            state = 'checked call'
            selectors = groups[candidate]
        elif i >= 0 and last <= spans[i][1]:
            state = 'within a checked replacement'
            selectors = groups[spans[i]]
        else:
            i = max(0, i)
            crossed = []
            while i < len(spans) and spans[i][0] < last:
                if spans[i][1] > first:
                    crossed.extend(groups[spans[i]])
                i += 1
            state = 'overlaps a checked replacement' if crossed else 'original call retained'
            selectors = crossed
        states.append((file, str(first), str(last), owner, state, '|'.join(selectors),
                       sha256(original[first:last]).hexdigest()))
    summary = (file, digest, 'parse issue' if issue else 'parsed', str(len(states)), issue, method[0] if method else 'HOL Light parser')
    return summary, states
