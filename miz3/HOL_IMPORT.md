# Importing HOL Light tactic proofs into Miz3

## Reading the generated proofs

The exporter runs the original tactics and uses their actual goals and hypotheses to write Miz3. An introduced variable becomes a `let`, an implication can introduce an `assume`, and an existential witness can become a `take` or `consider`. Conjunctions, the two directions of an equivalence, complementary cases, induction, and intermediate claims have separate presentation rules. Routine rewrites can share a justification. A source proof which uses one solver call can have a single justification. These rules apply across HOL theories. The exporter also handles a recurring list-induction pattern with nested cases.

HOL can construct a conjunction by folding `CONJ` over a list of theorems. For an explicit list, the importer can give each conjunct its own justification and finish with the fold's base theorem. When the source computes private lemmas before the fold, the importer keeps those proofs in their original OCaml scope. For tactic steps that cite one member of a nonrecursive group of private proofs, print the lemmas used by that step. The original tactic closures still evaluate the whole group. Recheck the written citations in ordinary HOL. The resulting proof of `SIGMAPI1_COMPLETE` passed the independent reader and the complete rewritten `Arithmetic/sigmacomplete.ml` article loaded with 52 checked proof bodies.

When HOL splits a conjunction into assumptions, the exporter first tries citing the original conjunction. If a tactic consumes the separate hypotheses, it emits the projections that make that justification replay. A tactic that performs several case splits can yield one flat list of HOL goals. If all leaves under a decision use the same routine rewrite, try it on the parent with exactly the assumptions already available there. Omit the decision only when this closes the parent. When the added assumptions describe successive complementary alternatives, the exporter writes nested `cases` and `suppose` blocks. Other multi-branch tactics use separate labels for their branches. When successive reductions introduce only justified facts, those facts can appear in the same proof block. Introductions, case arguments and induction steps retain their scopes. The arithmetic proof `LT_ADD2` exercises this distinction. A `let` consumes the next universal quantifier in the thesis. Keep quantified variables in source order. Combine consecutive binders of the same type. Sequences and series often alternate a sequence with its real limit.

For example, compare `ADD_SYM` in `arith.ml`, `REAL_INV_INV` in `real.ml`, and `FORALL_SUBSET_UNION` in `sets.ml`. Inspect what each claim tells a reader and whether the source argument survives. The presentation tag records how a body was generated. Some generated proofs still expose technical tactics, particularly when an assumption changes shape or a theorem is instantiated several times.

A proposed presentation must reparse and prove the original statement in the source environment. The importer checks it again with the reader's grammar and names. The batch independently reads the written proof and compares the complete sequent. The detailed tactic-tree rendering remains available when the structured renderer cannot pass its checks. In a source release, `miz3-reference/proof-presentations.tsv` counts the selected presentations and `correspondence.jsonl` identifies each selected body by hash and source position. When a new tactic proof falls back, its .presentation.txt in the checked corpus records the phase and reason. Older checked exports have no presentation tag.

For a list of tactics passed to `prove_by_refinement`, replay each entry on the first pending goal. HOL's `THEN` and `THENL` still govern branching inside that entry. Both the Rqe and Jordan wrappers can label intermediate assumptions, and Jordan also has a configurable per-step tactic. The same exporter presents the resulting proof tree. The rewritten ML keeps the original wrapper and statement quotation, with one checked Miz3 tactic in the list. When Jordan's historical per-step tactic is the standard identity tactic, omit it. The fallback writer also skips a single child whose conclusion, ordered hypotheses and labels are all identical to its parent. This keeps a later value of the mutable tactic out of an earlier written justification. An interactive sequence of `e` commands uses the same first-goal traversal.

The structured renderer tries ordinary HOL notation with the types of variables already in scope. Where a closed expression needs an explicit type, it tests annotations on the relevant subterms and removes redundant ones. Each candidate must parse to the original typed term. When only the later reader rejects a presentation, retry the spelling against both sets of HOL parsing rules. Both interpretations must recover the same typed term. A kernel-generated type name can still appear in a polymorphic clause. Inspect actual written proofs in multiple developments when changing this printer, including closed polymorphic expressions and numerals in a different overload context.

When a HOL constant shares a name with a Miz3 keyword, the renderer parenthesizes the mathematical name. For example, `n IN (from) 0` keeps `from` inside the formula and lets HOL infer its type.

A worked example is the generated proof of `LT_ADD2`. The two inequalities first yield the hypothesis needed by `LTE_ADD2`.

```text
forall m n p q. m < p /\ n < q ==> m + n < p + q
proof
  let m n p q be num;
  assume m < p /\ n < q [hyp];
  n <= q [sufficient2] by MATCH_MP_TAC LT_IMP_LE, hyp;
  m < p /\ n <= q [sufficient] by ASM_REWRITE_TAC [], hyp, sufficient2;
qed by MATCH_MP_TAC LTE_ADD2, sufficient;
```

The original proof of `INSERT_UNION` splits on membership, moves the case assumption into the goal, and invokes `SET_TAC`. The exporter can give that assumption directly to the same solver. Each `suppose` below has a justification that the independent Miz3 reader checked. The proof takes 263 bytes, down from 1,047 in the earlier export.

```text
!(x:A) s t. (x INSERT s UNION t =
(if x IN t then s UNION t else x INSERT (s UNION t)))
proof
  let x be A;
  let s t be A->bool;
  cases;
  suppose x IN t [case_hyp];
  qed by SET_TAC, case_hyp;
  suppose ~(x IN t) [case_hyp2];
  qed by SET_TAC, case_hyp2;
end;
```

For a corpus-wide review, start with `miz3-reference/proof-presentation-by-source.tsv` in the source release. It counts the literal branch and context replay helpers in the embedded proof bodies. Each body is identified by its selector and verified against its correspondence SHA-256 before counting. The two columns can overlap. A zero count says only that those helper names are absent. Review proofs from several mathematical files and compare the actual cases, chosen witnesses and facts a reader must follow. Use `proof-presentations.tsv` to see which renderer produced the chosen bodies.

For conditional statements, recover the two complementary assumptions from the executed HOL goals. Reduce the same Boolean choice in the parent and each child and compare the resulting HOL terms. Keep the case split and cite its assumption where the original solver needs it. Try the branch's original rewrite on the unreduced thesis before adding a preliminary simplification. Check the same rule on arithmetic and real algebra. The independently read bodies of `EXP_ZERO` and `REAL_POW2_ABS` take 256 and 352 bytes respectively.

A forward source tactic can add several facts while leaving the thesis unchanged. Use the subsequent proof to determine which facts it cites. For each of those, first try a known implication and premise and let HOL check the application. An example obtained by running the original HOL88 `RES_TAC` and independently reading the result is

```text
forall p q. p ==> (p ==> q) ==> q /\ p
proof
  let p q be bool;
  assume p [hyp];
  assume p ==> q [hyp2];
  q [fact] by MATCH_MP_TAC, hyp2, hyp;
qed by ASM_REWRITE_TAC [], hyp, fact;
```

In the UNITY progress theorem `LEADSTO_cor14`, the source resolver adds several consequences. The later proof needs one of these. In the verified structured version its justification cites the specialized progress rule, the two leadsto assumptions and the two derived unless facts. Four independent rewrites cite only the preceding claim. This replaced a 41,624-byte candidate that failed at the resolution step with a 3,973-byte proof that passed a separate ordinary HOL read.

Check the enclosing proof again when combining premises under a label. Some HOL tactics depend on the exact hypotheses of the theorem being resolved, including variables they may generalize. Record any failure under the original selector and keep its last checked text.


For polymorphic headers, remove a binder's type annotation only when the shortened text still parses to the original typed HOL term. Try the source and reader grammars if the development has changed notation. In `INSERT_UNION` typing the element `x` also fixes the element type of both sets. In sequence and series proofs keep the original order of quantifiers even when several nonadjacent variables have the same type. All thirteen diagnosed mixed-binder examples reread from disk. Eleven received a structured body, including `NET_DIV`, `SEQ_MUL`, `SER_SUB`, and `FLOAT_ADD`. The checked exports of `NET_LE` and `SEQ_SUBSEQ` still use the detailed presentation.

For a renderer change, compare written proofs on the same original sequents across developments. Include a proof that needs the distinction the renderer normally removes. The conjunction comparison covered 18 proofs in arithmetic, real arithmetic, sets, iteration, binomial coefficients and closure relations. Seventeen lost all standalone conjunct projections. `APPELL_SEQUENCE` retained four. Across this set the projection count fell from 49 to four. In `Library/prime.ml`, `MULT_LCM_GCD` went from three case splits to two and `LE_LCM` from six to four. Both shorter proofs also passed in a complete original file with just these two replacements.

Read the statement as well as the steps. A structured proof can still have an unnecessarily long header. If a later theory removes a notation, try the later HOL printer's spelling and check it in both grammars. In the pinned analysis development, `LIM_ADD`, `LIM_MUL`, `LIM_NEG`, `LIM_INV` and `LIM_SUB` together lost 112 explicit header annotations. All five limits, together with the controls `CONT_SUB` and `CONT_DIV`, passed the independent reader. The `LIM_ADD` header shrank from 584 to 141 bytes by spelling the limit relation `tends_real_real` and retaining ordinary arithmetic notation. Inspect an overloaded formula, a proof with alternating binder types, and an example where a case is genuinely needed. Use the independent reader's full-sequent comparison for every published change.

<details>
<summary>Read the checked proof of the real limit addition rule</summary>

The original proof rewrites real limits as net limits and applies `NET_ADD`. The point `x` is a free HOL variable declared as a Miz3 parameter.

```text
parameter x be real;
forall f g l m.
    (f tends_real_real l) x /\ (g tends_real_real m) x
    ==> ((\x. f x + g x) tends_real_real l + m) x
proof
  let f g be real->real;
  let l m be real;
  dorder (tendsto (mr1,x)) [sufficient2] by MATCH_ACCEPT_TAC DORDER_TENDSTO;
  (f tends l) (mtop mr1,tendsto (mr1,x)) /\
  (g tends m) (mtop mr1,tendsto (mr1,x))
  ==> ((\x. f x + g x) tends l + m) (mtop mr1,tendsto (mr1,x)) [sufficient] by MATCH_MP_TAC NET_ADD, sufficient2;
qed by REWRITE_TAC [tends_real_real], sufficient;
```

</details>

To revisit older checked proofs, pass `--refresh-presentations` with the previous native corpus as `--seed`. This reuses upstream proofs, declarations, and independently checked structured proofs produced with the same renderer. Earlier structured proofs and detailed tactic traces are reconsidered in the ordinary source runs. Seed archives without a producer version can still supply native proofs and declarations. Fresh archives record the renderer fingerprint, so an interrupted sweep can resume with the same renderer.

If an exported sequence of intermediate steps fails in the rewritten file, retry its original `--binding` selector with `--prefer-original-tactic`. The exporter checks the original goal and tries the original compound tactic before building its trace. The independent reader checks the full HOL sequent, and the rewritten file still needs its original-context replay. The archive records the preference and keeps those retry receipts separate from the default rendering.

Some compound justifications carry the tactic in a quoted OCaml string. Miz3 reads the quoted token with a buffer and preserves its escape sequences. The native regression includes a quoted token with over 80,000 bytes.

```sh
python3 miz3/run_hol_miz3_corpus.py --root . --out /tmp/structured-developments \
  --seed /path/to/hol-light-miz3-checked-corpus.zip --refresh-presentations \
  --profile Library/floor --profile 100/ramsey --defer-reader
```


These instructions use HOL Light commit `433477862bb90b328a593e012e09390e99b2439b` and the OCaml 4.14 toplevel. The importer uses HOL Light's OCaml parser to read the theorem binding, executes its source tactics, then passes those tactics and goals to Wiedijk's `prooftree_of_script` and `step_of_prooftree`. The output is a text file that the patched Miz3 checker can read in a separate HOL session.

A chain of sufficient conditions can otherwise acquire one nested `proof` per rewrite. Emit each already-proved intermediate formula at the point where it is used. A complete named lemma can move with its whole subproof, including any variables and hypotheses local to that lemma. Keep a scope when the surrounding steps introduce a variable, an assumption or an abbreviation, or act on the enclosing thesis. The exporter checks the flattened proof in native Miz3 and can retry the original grouping.

When an author introduces a name with `ABBREV_TAC`, look for the matching native `set` step. The exporter checks the fresh variable, the defining equality, the changed assumptions and the goal before using the abbreviation. An ordinary unlabelled `set k = ...;` lets the checker expand the name inside justifications. If a later tactic explicitly looks up the equation, the exporter labels the definition and can use `by SYM, definition` and `by SUBS, definition, result` to transport the result. Check the generated theorem with the ordinary citation horizon as well as the exporter's strict horizon. Both must recover the original sequent.

When a mathematical formula prints as nested applications of `(==>)`, inspect its compact spelling in the original syntax and in the reader syntax. Repeated set comprehensions require a stable name for HOL's implicit binder. Miz3 assigns this binder a capture-free name while parsing set notation. HOL's explicitly written binders retain their names. For a polymorphic formula, the exporter tries typing individual mathematical variables before it considers fully typed operator applications. A spelling must parse back to the same kernel term in the required scopes, and the complete generated proof passes through the ordinary reader.

A direct three-result `new_inductive_set` binding is a HOL declaration. The native importer checks its rule, induction and cases results against the corresponding projections in HOL's inductive-definition registry after expanding membership. Keep the defining call in the source file. A derived proof that uses an inductive set inside a larger expression still needs its own proof. Archive the canonical original sequent of each declaration alongside its receipt. The proof count includes only written and independently checked proofs.

A proof consisting of one HOL theorem rule can fit on one line. When the rule takes the statement itself as its argument, the exporter lets the Miz3 justification apply the rule to the current goal. For example, the infinite Ramsey development now gives `forall t1 t2. t1 /\ t2 ==> t1 by TAUT;`. If a transformation takes a previous theorem as input, keep the theorem name in the justification, as in `by CONJUNCT1 ADD_CLAUSES;`. A conversion that calculates a value may need its original argument, as in ``2 + 2 = 4 by NUM_REDUCE_CONV `2+2`;``. Check the compact spelling in the source environment and again with the ordinary reader. In the first sweep of 68 rule applications in `100/ramsey.ml`, 67 accepted the compact spelling and one retained its earlier checked proof.

### Refresh original bootstrap files

The mathematical core runs inside `hol_lib.ml` before an extension loads. Select its files with `--core-file`. Both HOL processes start once and serve isolated jobs for successive files. The producer observes the original definitions, tactic environments and eager local proofs as each selected file runs. The reader starts with ordinary stock HOL. Each finished file has a source inventory, written proof texts and an independent `disk.tsv` in its archive.

```sh
python3 miz3/run_hol_miz3_corpus.py --root . --out /tmp/miz3-core-refresh \
  --core-file nums.ml --core-file pair.ml --core-file arith.ml --core-file real.ml \
  --core-file sets.ml --refresh-presentations --seed /path/to/hol-light-miz3-checked-corpus.zip \
  --profiles-at-once 1 --jobs 1 --defer-reader
```

For each shortened rewrite citation, try the named source theorem on the original goal. Drop a specialization only when the shorter tactic produces the same goals and labelled assumptions. For commutative rewrites, a specialization can select a particular occurrence. Keep it when the general rule changes a different occurrence. The native regression checks both an addition identity and such a directed commutative rewrite.

When two consecutive rewrites close a goal, try their named rules in one justification. Re-run that justification on the original HOL goal and assumptions. For example, the independent IEEE fixed-point read produced

```text
forall fmt. &0 <= fulp fmt
proof
  let fmt be fformat;
qed by REWRITE_TAC [fulp; FFORMAT_RADIX_IPOW_LE_0];
```

A different pattern starts with an assumption and rewrites it into the thesis. Miz3 now accepts `by REWRITE_RULE [...], label` and `by ONCE_REWRITE_RULE [...], label`. These apply the HOL rule to the cited theorem and check the conclusion. Emit a sequence of forward claims when each original HOL rewrite changes the antecedent of the same implication. In the 2,402-byte version of UNITY's `LEADSTO_cor14`, four such claims replace four implications with identical consequents. The independently checked 3,973-byte version described above preserves the earlier stage for comparison.

## Convert and check a proof

Copy the archive's `hol-light/miz3/` files into `miz3/` of the pinned checkout. Start the regular HOL Light toplevel after building that checkout. Load the source development before importing its theorems. The example uses a theorem from the standard core.

```ocaml
needs "miz3/make.ml";;
needs "miz3/miz3_of_hol_input.ml";;
let text = miz3_of_hol_text (Filename.concat !hol_dir "pair.ml") "CHOICE_PAIRED_THM";;
let out = open_out_bin "choice.miz" in
Fun.protect ~finally:(fun () -> close_out out) (fun () -> output_string out text);;
```

In another HOL Light session with the same development loaded, run the checker and compare its theorem with the original. `check_file` can renumber labels and annotate its input. Use a copy if you need to preserve the original bytes. For an in-memory check, use `thm_of_string text`.

```ocaml
needs "miz3/make.ml";;
let checked = check_file "choice.miz";;
assert (aconv (concl checked) (concl CHOICE_PAIRED_THM) &&
        hyp checked = hyp CHOICE_PAIRED_THM);;
```

To run the regression from the HOL toplevel, use

```ocaml
needs "miz3/test_hol_import.ml";;
test_miz3_hol_import ();;
```

It exercises schematic parameters, same-named variables at distinct types, internally generated binders, polymorphic literals, named assumptions, sibling subproofs and the file checker's label renumbering. It also checks that an undeclared variable, an unproved claim and a proof hole are rejected.

During original HOL bootstrap checks before `sets.ml` defines `IN_ELIM_THM`, Miz3 can read proofs before loading `Examples/holby.ml`. Its default justification uses `MESON_TAC` at those positions. Once `IN_ELIM_THM` is available, the default uses the original `HOL_BY`. This allows the checker to verify converted core files at their original startup positions.

## Reading the generated steps

When a compound source tactic has a trace with explicit intermediate claims, the batch checks that trace against the complete original kernel sequent before selecting it. The batch keeps the original compound justification available if its trace fails the check. The independent reader checks the saved proof as usual.

A source tactic can introduce a conjunction as a premise and split the conclusion in the same refinement. When each branch is already among the introduced facts, the exporter shares the premise and checks a single citation. Later developments can also extend HOL's default rewrite net. For an intermediate `REWRITE_TAC` with an explicit list of theorem names, the exporter can use `PURE_REWRITE_TAC` if the ordinary reader's rewrite changed the subgoals. It compares every subgoal and its labelled assumptions in both environments before choosing that spelling.

The legacy `PROVE` wrapper in the transcendence article accepts theorems with hypotheses. For a closed theorem the exporter follows the supplied tactic. For an open one it checks a closed implication and restores the original assumptions in the ordinary reader. A binding such as `OLD_SUM = sum` can predate a library that rebinds the OCaml name `sum`. If the saved theorem is a registered HOL definition and the later name has changed, the proof cites the defining constant. That citation works at the original file position and after the later library has loaded.

- A leading `parameter` declares a free variable of the original HOL theorem. Its name and type survive read-back. The theorem keeps its original sequent.
- A tactic with named or ordered assumptions can cite `MIZ3_HOL_CONTEXT`. The strings are the original HOL labels and the numeric references supply the proved facts.
- When a HOL tactic clears its assumptions inside a nested proof, the next leaf can use `from INTEGER_TAC;` or another source tactic. Miz3's `from` clause suppresses the implicit preceding fact. The two number-theory examples `DIVIDES_EXP_MINUS1` and `INDEX_DECOMPOSITION` exercise this distinction.
- A binding ending in `top_thm()` can take its proof from earlier interactive commands. The importer follows a contiguous `g`, `e` sequence, handles `b()` by undoing the last refinement, and fills the open subgoals in HOL order. It also reads the geometry library's `interactive_goal` and `interactive_proof` wrappers through their original parser. In the source release the commands remain at their original positions so the file still demonstrates and updates the HOL goal stack. The binding itself evaluates the checked Miz3 proof.
- A step applying `MIZ3_HOL_BRANCHES` cites the source assumptions followed by a proved lemma for each subgoal, in order. The checker reruns the source tactic, instantiates branch lemmas at the new variables and supplies their premises from the branch context. Both helpers live in the checker.
- The reader retains local OCaml bindings used by a tactic. When an old overload would change a quoted HOL term in the checking session, it tries typed HOL syntax and verifies the spelling against the original term. Earlier values of arbitrary OCaml names still require the appropriate binding environment.

## Checking a development

Use the full source position and binding occurrence for shadowed names. The interactive entry point accepts one unambiguous binding and compares its result with the currently bound theorem. A definition or axiom is classified separately. Unsupported theorem-producing expressions report their source head.

For historical bindings, use the binding environment at the original declaration, including the HOL overloads. `Miz3_hol_input.reader_syntax` is initialized when the extension loads. Set it to `Miz3_hol_input.syntax ()` in the intended read-back environment before switching to an older source environment. A batch driver can call `Miz3_hol_input.import` with the captured original theorem and source position. Restore the read-back environment before parsing the emitted file.

Record source replay, statement read-back and complete text checking separately. Count a theorem as checked only when the file has zero Miz3 errors, its conclusion is alpha-equivalent to the captured conclusion and its kernel hypotheses agree. Save the original text for failures. Miz3 can return a provisional theorem alongside error diagnostics in `check_proof`. Use `thm_of_string` for a check that raises on errors.

## Run a whole development

Build the pinned HOL Light checkout in its normal OCaml environment. Run the following commands from its root. Each run takes an empty output directory.

```sh
python3 miz3/run_hol_miz3.py --out /tmp/miz3-core
python3 miz3/run_hol_miz3.py --out /tmp/miz3-card \
  --load Library/card.ml --select Library/wo.ml --select Library/card.ml
python3 miz3/run_hol_miz3.py --out /tmp/miz3-card-retry \
  --load Library/card.ml --retry /tmp/miz3-card --jobs 2 --seconds 420
```

The first command scans the original theorem bindings observed while loading the core. The second loads the cardinal library and checks the selected files. Add more `--load` and `--select` options for other developments. With no file selection, the run includes bindings in loaded dependencies. The driver also follows historical references from selected proofs. Use `--jobs` to set the number of isolated worker processes and `--seconds` to set the per-binding time budget.

The third command retries source, generated-text and independent checker failures from the first cardinal run. Supply the same load options so the source and reader have the same theory. Use `--binding` with an exact selector from `proofs/results.tsv` to reproduce one result. For example, the selector for the infinite cardinal square theorem at this revision is `@binding:Library/card.ml:935:4:CARD_SQUARE_INFINITE:0`. A successful process exit means both passes finished. Read the two TSV files for the outcome of each proof.

The producer loads source through a temporary view of the checkout with two observation hooks. It records the original value of each theorem before a later declaration can replace it. The input reader uses the source expression and its typed OCaml identifier paths to distinguish local variables from earlier global theorems. In the emitted text, `Miz3_import_facts.get` identifies an earlier theorem by its file, line, column, name and occurrence. A grouped declaration such as the two versions of `num_Axiom` can therefore retain its original dependencies.

A second, ordinary HOL session loads the same development and the Miz3 checker. It establishes each referenced historical fact by checking the earlier proof file. For every successful file, it compares the resulting conclusion and all hypotheses with the stored structure of the source sequent, modulo bound-variable renaming. The stored sequent is used only for comparison. The proof is reconstructed by Miz3.

Use `proofs/results.tsv` for the complete source inventory and `disk.tsv` for independent proof checks. The source inventory distinguishes declarations, complete proofs, unsupported sources, text-check failures and timeouts. A timeout records the actual budget. `proofs/checked.tsv` orders the files for independent rechecking. Each proof filename is the hexadecimal MD5 of the source selector followed by `.miz`. This is a path key. The command records SHA-256 source digests separately in `sources.json`.

To recheck an existing output in a fresh HOL session, load the development, then run

```ocaml
needs "miz3/make.ml";;
needs "miz3/miz3_hol_recheck.ml";;
Miz3_hol_recheck.replay ~jobs:3 ~seconds:60 "/tmp/miz3-core/proofs" "/tmp/miz3-recheck.tsv";;
```

A proof corpus can include definitions and axioms from the loaded HOL development. Their declarations are recorded separately and are excluded from counts of checked proof files.

The current importer expects an exported theorem to have an empty kernel hypothesis list. Its conclusion can contain free term and type parameters. An OCaml binding that produces a theorem with outstanding kernel hypotheses, or uses an unknown theorem-producing expression, receives a per-binding failure. Start from that binding's source and diagnostic when extending support.

## Compact an archived proof

Load the original theory and `miz3/miz3_readable.ml` before calling `Miz3_readable.compact_proof` with the saved proof text. The compactor shortens typed claims within their original lexical scopes and preserves the proof steps and their justifications. It uses the HOL parser to confirm the type and meaning of each change.

Use the independent archive reader to check the resulting proof against the original sequent. Rebuild and replay the rewritten source in its original loader before installing the new text in a source release.

## Run the remaining HOL Light developments

Use a stock checkout at the pinned revision for generation. Install the supplied importer under `miz3/` in that checkout. To see the development entry points and their source dependencies, run

```sh
python3 miz3/run_hol_miz3_corpus.py --plan-only
python3 miz3/run_hol_miz3_corpus.py --out /tmp/hol-corpus \
  --seed /path/to/hol-light-miz3-checked-corpus.zip \
  --profiles-at-once 2 --jobs 1 --load-seconds 1800 --seconds 240
```

The driver reads the three example lists and their multi-file load recipes in the pinned `holtest.mk`. It also inventories supplemental files. Tracing tools, alternate kernels and OCaml compiler extensions have separate build procedures. A stale `Library/apery.ml` test entry at this revision points to the development in `Examples/apery.ml`. That development loads `100/pnt.ml`. Give large profiles a suitable source-load budget. For example, select a single upstream entry with `--profile Multivariate/make`; the supplemental vectors entry is `--profile source/Multivariate/vectors.ml`.

Each entry gets its own observed and ordinary HOL processes, forked from separate warm cores. This matters when two developments declare incompatible constants or open different OCaml modules. Source replay uses the theorem's original OCaml and HOL environment, including its basic rewrite rules. Some older analysis proofs deliberately disable beta rewriting. Generated steps can preserve redexes used by those source tactics. The importer leaves the actual HOL tactics in Miz3 justifications.

On Linux, put `dmtcp_launch`, `dmtcp_command`, and `dmtcp_restart` on `PATH` and set `MIZ3_DMTCP_CACHE` to a persistent directory to reuse ordinary HOL dependency loads across runs. The corpus runner uses this cache with `--shared-first-need` and the batch runner uses it with `--initial-need`. An ordinary shared parent can fork both the producer and the independent checker from the restored context. Each image is saved after the ordered original needs and source-context checks succeed, before any proof export or rewritten source runs. The same image can therefore serve retries with different selectors, budgets, or printer code.

The cache keeps images for each compatible checkout, ordered dependency sequence, and loading profile. It records startup digests, the dependency-load receipt, and capture timings beside the image. A retry whose source prefix changes a loaded dependency uses a fresh HOL load. Set `MIZ3_DMTCP_REBUILD=1` for an explicit refresh. An image that fails to restore is retained with its failure record, and the next retry rebuilds it. Keep the DMTCP installation, HOL checkout, and cache at stable paths across restarts.

Independent runs can restore the same image concurrently. Each restore holds the image lock until HOL switches to its private request loop, then releases it while proof work proceeds. The `restart-*` directory beside the image contains that run's `restart.log`. Choose concurrency using the combined measured memory of the restored workers and their children.

For short retries that require a saved image, set `MIZ3_DMTCP_REUSE_ONLY=1` with `MIZ3_DMTCP_CACHE`. The runner reports a missing or unusable checkpoint before starting a fresh dependency load. This flag applies to ordinary workers that request a checkpoint. Instrumented workers still load their own context.

If the checkout now has newer cache startup helpers, put the original `miz3_shared_context.ml` or `miz3_source_expression.ml` bytes in a separate directory and set `MIZ3_DMTCP_STARTUP_DIR` to that directory. The supplied bytes select the existing image without modifying the checkout. After restoring, the worker loads the staged expression scanner if the saved process had a different version. The runner still stages the requested proof-checking runtime, and this setting requires a matching saved checkpoint.

The driver saves completed attempts under `archives/`. The producer records a source selector and sequent digest for reuse. The independent reader checks the saved proof against the complete original sequent. A dependency can occur in many upstream profiles. Count distinct selectors from `proof-index.tsv`; the index retains evidence for each check. Definitions and axioms have separate observations. A successful load can export zero theorem bindings.

Resume using the same output directory and seed. Completed ZIPs are validated on creation and retained. Place a file named `drain` in the output directory to let the current profile checks finish before stopping the worker. Remove that file when resuming. After changing the importer, use a fresh output directory for repairs and preserve the original attempt. Either extract a single profile and use `run_hol_miz3.py --retry`, or select the original upstream load with `--profile`. A `source load or importer failed` status has a raw `original.log`; an independently failed proof has its own `disk.tsv` row. `Boyer_Moore/make.ml` opens Unix and shadows HOL's `time`; its batch profile loads the checker's ordinary HOL_BY dependency before that open.

To archive native proof files, manifests, diagnostics and the complete profile ledger together, use

```sh
python3 miz3/package_hol_miz3_corpus.py --out /tmp/checked.zip \
  /path/to/previous-native-release.zip /tmp/hol-corpus /tmp/repair-run
```

## Place checked proofs in the original source files

```sh
python3 miz3/build_miz3_sources.py --out /tmp/rewritten /tmp/checked.zip
python3 miz3/verify_miz3_corpus.py --tree /tmp/rewritten --host "$PWD" \
  --runtime "$PWD" --out /tmp/source-checks --profile-archive /tmp/checked.zip
```

The builder uses locations returned by HOL Light's OCaml parser. In a direct `prove` binding it retains the original statement quotation and replaces the tactic with a quoted Miz3 proof. An OCaml theorem-producing expression has its result replaced with the checked text. Tuple and list bindings retain their original patterns. Shared expressions require successful proofs for every projected binding. `miz3-reference/unplaced.tsv` records unplaceable proofs. Every embedded body has a successful independent native disk receipt.

For a sparse staging tree, the batch verifier takes the stock HOL checkout through `--host` and the patched checker through `--runtime`. It groups files that use the same upstream driver in a fresh HOL process and compares each embedded theorem with its original sequent. Use repeated `--file` options for a smaller set. The optional profile archive supplies upstream entry points for source files that depend on a surrounding driver.

When a long driver stops, inspect its `embedded.tsv` and `returned-files.tsv`. The first records each sequent comparison as it happens. The second records a source hash only after HOL successfully returns from that file with all of its own proof positions checked during that invocation. A nested load has its own set of positions. The batch verifier keeps completed files from an interrupted group and retries the outstanding files. The original driver still needs a successful run to claim that it finished.

Build the full source distribution using completed verification directories. For example, in Bash

```sh
checks=()
for dir in /tmp/source-checks/file-*; do
  if test -f "$dir/verified.ok"; then checks+=(--check "$dir"); fi
done
python3 miz3/release_miz3_sources.py --tree /tmp/rewritten --out /tmp/hol-miz3.zip "${checks[@]}"
```

The ZIP includes the pinned source tree, patched Miz3 runtime, correspondence map and source SHA-256 values. The packager compares the bytes outside every replaced expression with the Git original. In the extracted tree, build HOL Light with `make` and run

```sh
python3 miz3/verify_miz3_sources.py --load Library/card.ml \
  --expect Library/wo.ml --expect Library/card.ml --out /tmp/released-card
```

The loader bootstraps the stock HOL core from the included originals so Miz3 can run. It then executes the revised extension files, including definitions and remaining tactic proofs, in source order. The rewritten foundational files can be compared at their original paths; their proof evidence comes from independent standalone checking. A `verified.ok` with its exact file hashes and `embedded.tsv` records a complete extension load. Earlier receipts whose files have changed do not certify those changed files.

Different upstream load orders can assign different numbers to HOL's inferred type variables. Every standalone proof keeps the exact sequent from its own original load. For a closed direct `prove` binding, the source packager can use one checked proof in multiple contexts when the serialized statements agree under a bijection of those inferred types. The source map retains each observed sequent's SHA-256. HOL applies the type substitution and checks that the returned theorem has exactly the source quotation as its conclusion. Named type variables, free term variables, constants and binding structure must agree. Run `python3 miz3/test_source_sequents.py` for the encoding regressions.

The observer also recognizes standalone theorem-producing calls in OCaml evaluation phrases, including direct `prove`, HOL_RULE demonstrations and selected decision procedures. These expressions have no upstream variable name. Their source selector uses `__miz3_expression_<line>_<column>`. The observer evaluates the expression once, checks that the result has HOL's theorem type, and saves it at that location. In the rewritten file the result remains an OCaml expression. The corpus summary counts these separately. Interactive tactic sessions ending in `top_thm()` need their preceding goal-stack commands for reconstruction. The source expression inventory and stored proof receipts distinguish those cases.

Some source files temporarily install a parser, such as the `correct` program-assertion notation for the factorial example. The source observer captures the parser registry, reserved words, binder and infix settings and overloads at the theorem. The emitter tries to reparse quotations in the independent reader's syntax. Rule-based demonstrations sometimes reparse a quotation with fresh internal type-variable names. Their checker can instantiate a bijection of those generated names and still checks the exact source sequent.

### Anonymous demonstrations and source syntax

The importer observes direct and timed theorem-valued demonstrations, including partially applied rules such as `time (HOL_BY [])`. HOL's typed environment identifies which results have type `thm`. The observer evaluates the original expression once. The replacement keeps an anonymous expression at the same top-level position. A selector such as `__miz3_expression_841_0` records the line and column. The source-ledger row marks such a replacement as an expression.

Some developments install a grammar while proving a theorem or change precedence later. The source observer records HOL's overloads, binders, fixities and installed parsers at each original theorem. If a previously declared infix has changed precedence by the end of the development, the importer checks candidate printed claims in both grammars. The independent proof run and the subsequent in-place source load supply separate receipts. `miz3-reference/source-load-failures.tsv` lists failed loads against a snapshot's source hashes. A proof is source-verified when the complete expected file passes.

### Developments with additional proof languages or open sequents

`RichterHilbertAxiomGeometry/readable.ml` supplies its own quotation expander and declarative theorem parser. The adapter uses both definitions from the original file. Its native proof retains the development's `StringToTactic` or `StepToTactic` justification. Original `NewAxiom` and `NewDefinition` calls stay in the source and are recorded as declarations. `top_thm()` needs its preceding interactive proof transcript and is tracked separately.

For Freek Wiedijk's earlier Mizar Light development, build its syntax extension with `make -C Mizarlight` in the built HOL Light checkout. Use `--profile Mizarlight/make` for the upstream load. The supplemental `--profile source/Mizarlight/duality.ml` uses the exact prefix of that driver ending with `duality.ml`. The next driver file introduces concrete types whose names previously denoted type variables. Prefix archives retain `dialect-prefix.ml` for standalone replay and identify the complete upstream driver for in-place checks.

Some HOL bindings have hypotheses. For `(UNDISCH o prove)`, the `.miz` text proves the original closed implication. The adjacent `.rule` file records HOL's `UNDISCH`. The independent checker applies that inference and compares the full resulting sequent, including its hypothesis, with the original. The in-place source evaluator performs the same inference. In the source map, `kernel_rule` and `proof_sha256` identify the checked replacement.

### Reading the file and profile ledgers

`proof-provenance-by-proof.tsv` records the origin of the exact selected proof body. The exporter writes a receipt with its original selector and checksums of the emitted text and the full original sequent. The release audits the receipt against the independently checked archive and the source proof's SHA-256. A changed body with the old receipt is counted as `changed_after_export`. Mark a proof text that required a manual correction with the `hand-edited` flag in its archived producer result.

`proof-provenance-by-file.tsv` splits checked proofs into bodies with direct exporter receipts, older bodies attributed to recorded automatic batches, hand-edited bodies, upstream Miz3, bodies changed after export, and unknown origins. It also counts proofs from runs with recorded source compatibility edits. `proof-provenance-history.tsv` tracks these counts per file across published snapshots. Compare automation and manual corrections on the same original selectors when the proof inventory has grown. Review that comparison alongside the type annotation counts and whole-file check results.

An older result can establish batch provenance when its producer transcript records a completed export and its result appears in both producer tables. The release matches its independently checked selector and full sequent to the original inventory and checks the published proof hash. The report links to the producer results table for these proofs.

When a selected batch completes its original load with some requested positions missing from the observer, the corpus runner keeps checking the positions it did observe. It records the missing selectors in `unobserved_selected_positions` and marks an otherwise successful batch as partial. The preserved target list supplies the denominator for `handoff/score_export_runs.py`.

`source-coverage.tsv` contains one row for each of the 677 tracked OCaml or HOL source files at this pin. Its counts refer to observed theorem bindings. A blank load-evidence cell means that a successful load inventory for that file has yet to be recorded in the archive. `profiles.tsv` gives the upstream entry points. `outstanding-profile-sequents.tsv` identifies the observed original sequents that still need a native proof or a recorded declaration. Each archived attempt retains its original outcome after a repair succeeds.

New corpus runs record successful calls through the HOL source loader in `load-trace.tsv`, with the file path and digest of its source bytes. This includes auxiliary files that define functions or run tests without exporting a theorem. The upstream CaDiCaL and MiniSat test drivers each execute 61 formulas. The resulting Boolean tables appear in the HOL logs. The corresponding theorem count comes from the source bindings that actually returned theorems. Use the proof-producing executables described in `Cadical/README`, `Minisat/README` and `Minisat/zc2mso/README`.

Pass the matching native ZIP to `release_miz3_sources.py --corpus` to include these ledgers in the full source distribution. The release builder checks the revision and the selector inventories before joining them. A run that checks only selected bindings can contribute proofs while its full profile remains pending.

The corpus runner refreshes its exact-sequent cache when an independent profile finishes. A concurrent HOL process reads that cache after loading its original development. Among pending entries, the scheduler prefers unrelated developments while a prerequisite is being checked. Static dependency information only affects the processing order. Reuse requires the selector and the digest from the observed original sequent. For a small reproduction, run the profiles `Library/binomial` and `100/combinations` consecutively with `--profiles-at-once 1` in an empty output directory. The first run yields 27 checked binomial proofs and the second adds two combinations proofs.

A rule application can return a theorem with several hypotheses. For these bindings the importer applies HOL's `DISCH_ALL` to the original rule expression and verifies the closed implication in Miz3. The `.rule` file gives the number of `UNDISCH` inferences needed to restore the hypotheses. A one-hypothesis archive still uses `UNDISCH`. The independent reader and the embedded source evaluator restore exactly that many hypotheses and compare the entire sequent, including a conclusion which may itself be an implication. `Library/calc_real.ml` contains five successive applications of `STEP_EXP_RULE` of this kind.

Some upstream developments already contain native Miz3 quotations. `thm` applied to a Miz3 quotation is recognized in both named bindings and standalone evaluation phrases. The importer keeps the quotation text after HOL's leading semicolon marker. Native text can derive its statement with `thus`. The producer checks the resulting HOL theorem and the independent reader parses and checks the written text again. `upstream-miz3.tsv` identifies these entries within the proof total. The ordinary upstream sample sessions load `miz3/make.ml` before their source files.

A successful source load and completeness of its binding inventory have separate evidence. A selected-binding repair contributes its exact proofs. A file can be credited as fully covered through another development once a complete original file inventory has receipts for every sequent. `profile-evidence.tsv` points from individual implementation files and external drivers to documentation in the pinned source tree. An external build's actual result and compiler diagnostic are in the run linked by `profiles.tsv`.

Miz3's upstream examples run their proof quotations while the ML file loads. The corpus driver gives those original steps the configured proof time budget in both HOL processes. A shorter timeout explicitly written in the development still applies. For `miz3/Samples/irrat2.ml`, install CSDP on the execution path. Its cited `SOS_RULE` tactic uses `Examples/sos.ml` to call CSDP and reconstruct the HOL proof.

The full-source ZIP can include a separate syntax inventory of literal `prove` and `time prove` calls. Check `miz3-reference/proof-site-files.tsv` for the parser result of each original file. In `proof-sites.tsv`, a call within a replaced expression is linked to the checked enclosing selector. A retained function-local lemma can remain after every exported theorem in the same file has a receipt. A local call may also run repeatedly with different goals. Inspect its actual use in the original theory before assigning a theorem or counting it as translated.

The native justification cache keys a cited theorem by its complete HOL sequent and the labeled assumptions visible to its tactic. The `TOBIAS` sample exercises this when a proof by cases ends before `r` is generalized. `stock-comparisons.tsv` links the unmodified upstream checker result to the independently read original quotation. The regression in `test_hol_import.ml` asks for the same conclusion under two different sets of hypotheses.

To observe a local initializer proof, set `Miz3_binding_log.local_sites` to a list of pairs of pinned source paths and original byte offsets before loading the source under the observer. The supported form is a named proof in the first nonrecursive ML let-group of a top-level value initializer. Its original expression runs once in its lexical position. Generate the native proof, replay it from disk, and run the complete rewritten development. `local-proofs.tsv` indexes these proofs. The original ML binding names stay in the released file.

The corpus CLI accepts repeated `--local-site FILE:BYTE` arguments. Specify the original loading profile and use `--include-binding-directory` if the site is in a file loaded by the profile's driver. For example, `Library/isum` executes the full original `Library/isum.ml`. Its two initializer lemmas and the private theorem installed as a congruence rule start at bytes 1481, 1636 and 13144. Each requested offset counts toward coverage when the observer records a theorem there during the original load. The corpus runner keeps the proofs it observed and records missing offsets in `unobserved_local_sites` for a partial batch. The independently started reader uses the ordinary uninstrumented development.

```sh
python3 miz3/run_hol_miz3_corpus.py --root . --out /tmp/isum-native \
  --profile Library/isum --local-site Library/isum.ml:1481 \
  --local-site Library/isum.ml:1636 --local-site Library/isum.ml:13144
```

A top-level expression of the form `let lemma = prove (...) in register lemma` keeps its registration code in the released source. The program can also execute a local proof when called later with an input term. Its executions must be studied in their runtime context.

The source audit identifies proof-generating functions separately in `proof-generators.tsv` when their type was observed during an ordinary source load. For example, `VECTOR_ARITH` and `MATRIX_ARITH` in `Multivariate/vectors.ml` both accept a HOL term and compute a theorem when called. The ledger records their original call expressions, byte offsets and actual `term -> thm` signatures. Their theorem-producing callers can have independently checked Miz3 bodies.

The standalone and corpus runners observe local proofs evaluated during the initialization of registration expressions, functions, tuples of functions, standard tactic and conversion compositions, type definitions, and specifications installed with `new_specification`. They also observe definition witnesses when a standard rewrite rule normalizes the declaration's result. The observer uses the OCaml result type when it can infer it from the available environment. It recognizes function expressions and compositions such as `THEN`, `THENL`, and `THENC` from their syntax. The reader follows successive and nested OCaml `let` initializers. When a tactic cites an earlier private lemma, the written Miz3 proof refers to the source selector of that lemma. The independent HOL reader checks the preceding proof from disk before resolving that reference. A `--local-site` request for the dependent lemma also captures its private prerequisites. Calls inside function bodies execute when the function is called and remain in the original ML. The importer skips a static call when it depends on an unsupported local value.

When the parser identifies an eager local initializer and the tactic that follows it, source assembly can keep the initializer and place a checked outer proof at the remaining tactic. This also preserves a separately checked local proof when the outer rendering has no citation to that lemma.

A proof of a conjunction can supply several theorem bindings through `(CONJ_PAIR o prove)`. The observer follows eager `let` initializers inside the original tactic argument, so their proofs can be selected by byte offset and checked in their original lexical scope.

A local HOL quotation in an eager initializer can supply a term argument to a tactic. The observer leaves the original argument in place and the exporter reconstructs its lexical binding from the quotation. It also recognizes quotations bound by tuple patterns. For example, the `inst_bitpat_numeral` initializer in `Library/bitmatch.ml` uses a local `x:num` as the witness for `EXISTS_TAC`.

A rewrite conversion can evaluate a literal theorem proof while constructing its list of rules. The observer saves the theorem at the proof call's original byte range. It follows literal lists assigned to local values and the rule-list argument of standard rewrite and simplification operations. In `Examples/cooper.ml`, this captures the rule passed to `GEN_REWRITE_CONV` when constructing `FORALL_ELIM_CONV`. It also captures the two rules supplied to `ONCE_REWRITE_RULE` in the real exponential and logarithm converters in `Library/calc_real.ml`.

A proof passed directly to a tactic such as `ASSUME_TAC` is evaluated when OCaml constructs that tactic. The source scan gives these calls their own byte ranges, including calls inside tactic lists. Use `--local-site FILE:BYTE_OFFSET` to observe a selected call at its original evaluation point. The scan requires each reference to an enclosing local binding to come from a recorded proof or a supported closed expression.

A local function of the form `let prove_here goal = prove(goal,tactic)` can supply several eager proof initializers. When the tactic has no local dependencies and the initializer supplies a literal HOL quotation, the observer records the result of the original function application. The exporter uses the quoted statement and the fixed tactic to construct its proof. The source builder replaces the application at its own byte range.

For an upstream Miz3 sample whose emitted proofs are all original native quotations in one source file, the independent reader opens each saved `.miz` file at its original ML expression position. It compares the complete original sequent before returning the theorem to the rest of the source. This preserves declaration order when names are rebound. The producer still executes the original file. The independent step uses the configured checker budget and restores the former setting before the next ML expression. The native ZIP retains `native-reader.ml`, `native-replay-source.ml`, and the hashes of the substituted proof expressions in `native-replay-positions.tsv`.

A completed original profile can have an empty proof manifest. For example, `Examples/rectypes.ml` evaluates recursive datatype declarations, and a repeated profile can find all of its original theorem sequents in a checked seed. The worker validates the manifest against the producer's successful proof rows. For an empty manifest it writes an empty `disk.tsv` and an explanatory `disk-plan.json`. The original source load, exact binding inventory and producer classifications remain in the archive. A failed producer row keeps the profile partial until that sequent receives a verified repair.

Time the original HOL load, proof production and independent read separately. The producer executes HOL tactics to discover intermediate goals. Miz3 then resolves the citations in the proposed text and checks the inferences. A direct theorem rule or a proof with one tactic can go straight to checking the printed justification. If the short form fails, the importer executes the original expression to build its fallback. For multi-step proofs, tactic replay still supplies the intermediate goals. A direct procedure applied to the original stated goal gets the normal source-proof time allowance when checking its one-line citation. For example, the two algebraic reductions in `100/cubic.ml` call HOL's `COMPLEX_FIELD` procedure. The more expensive speculative renderings keep a bounded search budget.

The two parallel settings control different work. `--profiles-at-once` runs independent developments concurrently. `--jobs` forks proof checkers inside each development. On one machine the processes share its CPU and memory limits. Start with one proof worker per profile when running several developments. Include independent readers and complete rewritten-file checks when measuring machine utilization.

A small article can bring thousands of earlier bindings into the observed HOL context. For a targeted import, add `--entry-bindings-only`. HOL executes all entry files in the order specified by the upstream profile. The exporter inventories their bindings and includes historical proofs cited by a written body. Add `--include-binding-directory DIR` to inventory bindings from other tracked files under that directory when the original load visits them. The sealed profile records which of those files actually loaded. A partial reader checkpoint gives credit for the individual proofs it checked. Geometry articles that invoke `REAL_SOS` need CSDP on the PATH of both HOL sessions. The original demonstration phrases in `Library/pratt.ml` similarly require PARI/GP (`gp`).

Use `--checker-before-source` for a development that rebinds an OCaml identifier or a HOL parser name used when Miz3 starts. The producer and independent reader both initialize the checker before running the original source. The run archive records this order. Corpus and batch runs also retain each exact Miz3 module in their output's `modules` directory under the SHA-256 digest listed in the archive's runtime manifest.

For example, the pinned `holtest.mk` recipe for formal inequalities loads `Formal_ineqs/make.ml`, then `examples.hl`, `examples_poly.hl` and `examples_flyspeck.hl` from that directory. The first file sets up the verifier and its load path for the three examples. Run the recipe as one profile to preserve those bindings.

```sh
python3 miz3/run_hol_miz3_corpus.py --root . --out /tmp/formal-inequalities \
  --profile Formal_ineqs/make-ineqs --profile 100/descartes \
  --shared-first-need Multivariate/realanalysis.ml \
  --entry-bindings-only --include-binding-directory Formal_ineqs \
  --profiles-at-once 1 --jobs 1 --load-seconds 14400
```

In a full import, the exporter runs the requested article's bindings and their historical proof dependencies first, then processes the other observed sources. The final proof index retains HOL's original binding order for independent replay. This matters on long-running imports because the most recent article can be only a few of the thousands of bindings an observed load brings into scope.

For developments with the same first dependency, the command below builds separate observed and ordinary HOL contexts. Each process evaluates the dependency once. Each profile then starts in an isolated fork. HOL's OCaml parser must find the same first `needs` command in the first file of each profile, and that file's entire syntax tree must agree before and after the shared load. Later entry files run in order inside that fork. Each sealed run records the source digest, dependency digest, syntax-tree digest and preparation time in `shared-first-need.tsv`.

```sh
python3 miz3/run_hol_miz3_corpus.py --root . --out /tmp/analysis-developments \
  --profile 100/lhopital --profile 100/stirling --profile 100/piseries \
  --shared-first-need Library/analysis.ml --profiles-at-once 1 \
  --seconds 1800 --load-seconds 14400
```

When collecting the bindings of individual entry files, add `--entry-bindings-only --ordinary-shared-parent` to the shared-first-need command. Stock HOL evaluates the shared prerequisite once. One fresh fork installs the observer and loads the original entry. A second fresh fork loads the original entry and rechecks the written proofs. Each fork verifies that the producer's binding observer is absent at startup. The profile records the parent and child PIDs, and the prerequisite receipt is labeled `ordinary-parent`. Use the separate observed prerequisite when the inventory must include its bindings.

A driver can start with several consecutive `needs` commands. Pass each one after the first with `--additional-shared-need FILE`, in source order. The ordinary parent checks those exact initial OCaml phrases and records each original file digest and load time. With `--include-binding-directory EC`, it additionally checks that no requested EC source was loaded ahead of the observer. The elliptic-curve driver begins with `Library/pocklington.ml`, `Library/primitive.ml`, `Library/grouptheory.ml`, and `Library/ringtheory.ml`. Its subsequent `loadt` calls run in the article forks.

A development can rebind the ML name of a HOL definition. In `100/reciprocity.ml`, `nproduct` is defined again after importing `Library/products.ml`. When an earlier cited theorem is exactly the primitive definition stored by the HOL kernel, the importer emits a lookup in `definitions ()`. The resulting proof can be checked after the ML name has been rebound. When the definition registry records several equations for the same constant, the importer cites the equation that matches the exact original sequent. The independent checker resolves that citation using the sequent digest. Other historical proof bindings continue to use their checked proof files.

For upstream Miz3 quotations, the native checker uses Wiedijk's deferred subproof justifications. For proofs generated from HOL tactics, the text reader can supply an already proved intermediate fact before a later tactic generalizes a variable. In Richter's `AtMost2Sides`, using that tactic-oriented behavior for an original quotation made a set inference time out. The original quotation and its disk replay now use the same deferred behavior. The source builder emits `Miz3_inline.native_theorem` for these quotations. To check a standalone original quotation directly, use `miz3_native_thm_of_string`. The geometry driver can use the source-position reader when its original startup matches the pinned Miz3 startup followed by `HilbertAxiom.ml`.

## Source settings and alternate editions

The native Lagrange sample changes `horizon` between theorem bindings. The importer records the automatic prover and horizon visible at a native source binding. The ordinary checker rereads the physical proof file while executing the original file at that position. If the manifest includes generated proofs from an earlier dependency, it reads those in a separate pass and checks the original sequents of any source-position prerequisites.

The Unity and Arithmetic drivers bind OCaml identifiers also used to compile Miz3. The corpus driver compiles the checker in the original core, then observes the whole development. HOL88 `prove_thm (name, statement, tactic)` and `TAC_PROOF (([], statement), tactic)` use the Miz3 tactic translator. When their original tactic spans are available, the release keeps the surrounding call, theorem name and statement. Unity's infix and binder definition constructors run as written.

The two Richter native geometry editions share their mathematical content. The font edition's documented Emacs conversion emits set difference at 112 occurrences where the ASCII edition uses point deletion. In a release containing the completed edition receipts, `miz3-reference/source-editions.tsv` links the corrected ASCII rendering, the Unicode source positions, all original sequent digests and the corresponding native proof digests. To execute the normalized edition in a fresh HOL Light session from the release root, run the following.

```ocaml
needs "miz3/make.ml";;
let font_original_thm = thm;;
let thm steps =
  try font_original_thm steps with Mizar_error(_,(0,n,0)) when n > 0 ->
    let original_timeout = !timeout in
    Fun.protect ~finally:(fun () -> timeout := original_timeout) (fun () ->
      by_item_cache := undefined; just_cache := undefined;
      timeout := 1200; font_original_thm steps);;
loadt "miz3-reference/source-editions/RichterHilbertAxiomGeometry/miz3/FontHilbertAxiom.ml";;
```

All 198 normalized bindings matched their original HOL sequents. The independent stock run retried `EuclidPropositionI_28` once after its initial 50-second inference budget. The driver above reproduces the retry policy and requires a successful Miz3 check.

For the explicit two- and three-second `TIMED_TAC` calls in `miz3/Samples/other_mizs.ml`, the file runner attempts the original wall-time allowance first. If HOL raises `Timeout`, it repeats the same tactic on the same goal once with 60 seconds. Each retry appears in the original or independent HOL transcript and in `explicit-timing-retries.tsv`. Loading the file directly uses its original timing.

The batch launchers copy the Miz3 ML files once at startup and use those exact bytes in both ordinary and observed HOL sessions. Mathematical source files come from the pinned development. A long-running job can therefore finish while the working importer is edited. Canonical run archives include `toolchain-runtime.tsv` with the observed file hashes. For a private core lemma, give the ordinary two-session command `run_hol_miz3.py --binding` its full source selector. The observer starts collecting that byte position during the original core bootstrap.

For a resumed profile, `toolchain-runtime.tsv` records the frozen producer sources. A different frozen reader writes its hashes in `reader-toolchain-runtime.tsv`. An injected resident worker may have no frozen-source receipt. The per-binding original and disk checks still run.


## Recovering an interrupted development

After the original load returns, the runner records `original-loaded.ok`, `inventory.tsv` and `loaded.tsv` before starting a deferred checker. The inventory includes the digest of the original HOL conclusion and every hypothesis. The serializer requires only the stock HOL kernel. If checker startup fails, retain these files and the load trace for the retry. The article `100/e_is_transcendental.ml` introduces the global HOL constant `g : num -> num -> real list`. In that profile initialize Miz3 before the article in both processes, since a checker startup example uses `g` as a free variable. For comparisons to an ordinary source-only load, retain the original sequent bytes. Each completed proof now commits its original kernel sequent before its result row. If production stops before the profile index is written, read the finished rows against that inventory, check each dependency before its consumers, and send the resulting manifest through the ordinary independent reader. The runner records omissions in `interruption.json` and keeps the profile partial. A written proof first enters published coverage when its independent row says `checked`. For an older archive containing proof text alone, repeat the original observation with the same driver, load order and local-proof instrumentation. Compare the newly observed sequent to the earlier inventory before replaying the recovered text. Keep a row for every mismatch.

The batch source verifier groups files with the same ordered upstream load commands in one ordinary HOL process. It writes the usual per-file receipts and records the shared run in `shared-load.txt`. If the combined check fails, it retries those files individually so a missing binding in one file does not hide a successful check of another. Different load sequences run in separate processes controlled by `--jobs`. Resuming in the same output directory checks the context fingerprint and the per-binding receipts. Changes to the HOL sources, checker, archived sequents or prerequisite proofs trigger a fresh comparison. An unchanged edition can resume without starting the HOL toplevel.

If the ordinary reader exits after its original theory has loaded, the runner collects the completed per-proof kernel comparisons in `disk.tsv`. A successful row needs a matching original sequent, a written proof and a successful receipt for every historical prerequisite. The remaining rows identify an interrupted check, a failed check, or a missing prerequisite. `reader-interruption.json` records the counts for that attempt. On retry the runner moves the previous receipt directory aside before starting the reader. Source-position readers retain their separate replay evidence. An unexpected source or reader exit writes a phase-specific `.exit.json` receipt. On Linux it includes the process exit code or signal when the wait status is still observable. The cgroup out-of-memory counters describe the whole machine during that interval. A change in those counters alone cannot identify the killed process.

Some developments modify tactic settings while they load. Jordan changes `labels_flag` and `EVERY_STEP_TAC` after earlier refinements have already run. The observer captures their values when it sees the original theorem binding. Restore those values during source replay and restore the caller's settings on return or exception. In a fresh ordinary HOL core, load `miz3/test_source_settings.ml` and run `test_miz3_source_settings ();;` to exercise both transitions with the upstream refinement wrapper. Track the outcome of each affected proof separately.

### Paired definitions and correctness theorems

In the Arithmetic development, `OBJECTIFY rules "constant" law` declares a HOL constant and returns its defining equation together with a correctness theorem. Keep the defining call at the original position. When replacing the second tuple component, discard the returned correctness theorem and independently prove the statement from the defining equation, the supplied rewrite rules, and the earlier characterization `law`. The reader resolves the defining equation by its unique constant head in HOL's definition registry. A second call to the generator in the same context attempts to redeclare the constant.

For `OBJECTIFY_RTC` and `OBJECTIFY_RTCP`, the first argument proves the meaning of one step. Instantiate the previously proved ordinary or parametrized arithmetic closure theorem with it. Rewrite using that instance, the defining equation and the last argument, which characterizes the HOL relation. The exporter obtains both arguments from the source expression. The original declaration executes once at its tuple binding, and the reader checks the second component independently.

For a new generator, record the original sequents of both components. Check each written proof in an independent HOL process and load the edited file through its original driver. For example, `Arithmetic/make.ml` sets `prioritize_num()` before loading the prerequisite libraries. The dedicated tests for `ARITH_DIVIDES`, `ARITH_PRIME`, `ARITH_PRIMEPOW`, and `ARITH_RTC` check both the independent proof and its tuple position.

### Tracing a slow proof

Keep the original sequent and the emitted Miz3 file when a worker exceeds its budget. Measure the original tactic steps, proof formatting, and the ordinary read separately. A wall-clock timeout covers all three operations and any time spent sharing the processor. The reader can reproduce a failure from the saved text without another export.

For example, the four commands in `Rqe/work_thms.ml` for `HD_APPEND1` finished in milliseconds. The delay occurred after `LIST_INDUCT_TAC` had returned its branches. A cited, universally quantified induction case also happened to be a recursive equality. Match the case against the branch before trying to rewrite with it. Check the generated proof at citation horizons zero and one and compare both results to the original kernel sequent.

When a proof works at its binding but fails after a full development loads, compare the ordinary reader's basic rewrite rules to the ones at the binding. The Jordan development adds `IN` to those rules. An earlier intermediate fact may still contain membership notation when a goal has already simplified it. The checker can simplify the cited theorem and goal under the same rules, then use HOL matching. Keep a test of the written proof with the rule both present and absent.

### Checking bootstrap and native sample files

Jordan's `local_definition` qualifies the HOL constant named on the left of its defining equation. The OCaml binding can have another name, as in `open_DEF` for `open_`. Read the head from the original HOL quotation and require the exact theorem object in HOL's definition registry. In a separate ordinary load, compare the entire returned sequent to the one recorded at the original binding. Record these entries as declarations.

Run a foundational file with `--core-file FILE` to observe it while `hol_lib.ml` loads it. The loader records the digest after the file completes, including for files that only define OCaml functions. Inspect both `load-trace.tsv` and `inventory.tsv`. An empty theorem inventory can accompany a successful source load.

A tuple of ML tactics can contain eager proof initializers inside a local module. For these cases, `Miz3_source_spans.write` finds theorem rules applied to literal HOL quotations and gives their original byte ranges. Select the corresponding `--local-site FILE:BYTE_OFFSET` entries. The original source must actually evaluate every selected expression. Compare the written proofs with these observed theorem values in an ordinary reader.

The upstream `miz3/make-test` recipe loads `miz3/test.ml` twice. Retain the occurrence number when matching a manifest entry to its native quotation. Replay each saved quotation at the matching visit with the original notation, default prover and earlier bindings. Install the native observer after the suite loads its own checker and before either test load. Track the actual theorem returned by the quotation checker and its proof settings at each binding across all sample files. In the pinned two-pass suite this recovers eight second-visit proofs, including `LAGRANGE`, `PROJECTIVE_DUALITY` and `ROBBINS`. For a sample with an explicit one-, two-, or three-second deadline, the runner first tries that sample's original limit. The one-second setting restored by `robbins.ml` also affects later samples, including `forster.ml` and the second suite visit. On a HOL `Timeout` at a registered short deadline, the runner logs the sample path, original limit, retry allowance and goal digest, then retries the same tactic once.

### Checking a large development in stages

When the same source is loaded twice, keep both independent reader receipts. If both visits return the same complete sequent, the source tree shows the first proof at that position. `miz3-reference/repeated-source-visits.tsv` links later visits to its source position and records whether their proof bytes agree. The corpus retains the proof written for each visit.

The stock bootstrap can shadow a core theorem cited by an extension. The source builder records the ordered premises of each affected proof in `miz3-reference/prerequisites/by-binding.tsv`. The source checker reads their written proofs and compares their original sequents when it reaches that binding. For example, `Library/analysis.ml` selects real overloads before its proof of `real_le` cites the earlier `REAL_NOT_LT`. Reading that premise while a different development has selected natural-number overloads can give a spurious failure.

Once a profile's original HOL run is complete and its independent reader has loaded the theory, the reader records each exact sequent comparison as it finishes. To package the completed portion while that reader continues, use the same work directory that contains its `original.ok` and `independent-loaded.ok` markers.

```sh
python3 miz3/run_hol_miz3_corpus.py --checkpoint-reader RUN/work-PROFILE_KEY --out reader-checkpoint
```

The archive in `reader-checkpoint/archives` contains the on-disk proof and original sequent for each included selector. It requires the ordinary reader's successful receipt and all earlier proof dependencies. Repeating the command grows the checkpoint. The profile ledger describes it as selected bindings until the entire original job finishes and seals its own archive.

When a HOL tactic specializes an assumption or applies a function to both sides of an equality, the exporter can state the resulting fact at the point where it is used. It checks the source inference against each possible premise and retains a citation only when it gives the actual derived HOL proposition. A rule such as `SPEC` can display its predicate as an ordinary HOL quotation. The exporter parses the OCaml expression again before selecting the shorter notation and checks the written Miz3 proof in both source and reader grammars.

### Finding the published proof text

In the paired checked-corpus ZIP, look up a theorem in `source-proofs.tsv`. The `proof` column gives its standalone Miz3 member, and the two SHA-256 columns identify its text and original sequent. These are the exact bytes selected for the rewritten HOL file. The broader `proof-index.tsv` lists the selected text first, followed by any other independently checked versions of the same binding. When packaging a corpus locally, pass `--source-tree` to `package_hol_miz3_corpus.py` with the tree produced by `build_miz3_sources.py`.

### Keeping the HOL statement once

For a direct `prove` call with a generated Miz3 proof block, the original HOL quotation can supply the thesis. To generate this form for a file, pass `--stated-goals 100/combinations.ml` to `build_miz3_sources.py`. The option is repeatable and accepts `'*'` for the whole input. `Miz3_inline.prove_block` parses the block with the free variables of the original HOL term and checks its proof against that term. The ordinary reader still checks the standalone text with its own theorem header. The correspondence table stores the omitted prefix so the publisher can recover the exact standalone bytes and verify their digest.

The same option works for a single direct justification. For example, the original quotation for a Ramsey arithmetic fact can be followed by `{miz|by ARITH_RULE;|miz}`. The reader checks the justification against the original typed term. The standalone proof still states the theorem in full. If the split between the statement and its justification is ambiguous, the builder keeps both together. Load the rewritten file through its original entry before publishing this edition. A complete source receipt identifies the exact file bytes tested. Proofs with automatically invented type variables and upstream native Miz3 quotations retain their standalone form.

### Rechecking at the original source position

In `Logic/unif.ml`, the proof of `WF_FINITE_LEMMA` quantifies over an arbitrary relation written `<<`. Later in the same development, `Logic/lpo.ml` gives that spelling to a constant on terms. Replaying the earlier proof after loading the entire development can change the interpretation of a tactic quotation. Use the original source through the theorem's closing `;;` in both HOL processes. The original full-driver run supplies the expected sequent.

```sh
python3 miz3/run_hol_miz3.py --root . --out wf-at-source \
  --load Logic/make.ml --through-binding '@binding:Logic/unif.ml:23:4:WF_FINITE_LEMMA:0' \
  --spans spans.tsv --reference-sequent "$original_sequent" --seconds 500
```

Supply the byte spans from `Miz3_source_spans.write` on the original checkout and the archived `.sequent` for this selector. The final load may name the theorem’s file or an enclosing driver. For nested drivers, give the intermediate source paths in execution order with repeated `--via FILE` options. Each original loader must contain exactly one direct load of the next file. For example, `Examples/miller_rabin.ml` reaches `Library/binomial.ml` through `Library/primitive.ml`, which first loads the integer and integer-sum libraries. The runner records the full-source and prefix hashes, compares the producer's original sequent with the full driver's, and checks the written proof in a fresh ordinary HOL session at the same position. This establishes the individual binding. A complete rewritten-file receipt still requires loading the whole file.


### Citations inside an OCaml module

A standalone proof may cite `Ipow.IPOW_NUM` after the integer-power library has loaded. During initialization of `module Ipow`, OCaml already has the local theorem `IPOW_NUM`. The module itself becomes available after its body returns. The source builder passes that earlier theorem to the inline checker through its typed `~facts` argument. The checker resolves qualified OCaml identifiers in justifications against those values. The proof text in the archive and the citation on the page remain identical.

Check both contexts after changing the source builder. In `Formal_ineqs/lib/ipow.hl` the complete rewritten file returned after all 58 original sequents matched. In `Formal_ineqs/lib/ssreflect/ssreflect.hl` all ten matched. Keep the file-return receipt alongside the per-proof receipts. A reference to a module-local conversion requires its own typed value at the source position. For example, `Pm_eqn4_lhs.INT_OF_REAL_CONV` in the transcendence article has type `term -> thm`. At original line 2078 the source builder supplies this conversion through the typed `~conversions` argument to `Miz3_inline.prove`. It recovers the signature from the ordinary HOL module listing and checks the binding occurs before the proof. The ordinary reader accepts the same proof text. A complete load of the rewritten article matched all 175 sequents and returned the file, including the final theorem about `exp (&1)`.

The same mechanism accepts HOL terms supplied through the typed `~terms` argument. In `Formal_ineqs/arith/num_exp_theory.hl`, `NUM_EXP_DIV1` constructs an intermediate goal with the earlier OCaml values `base_const` and `mul_op_num`. Look up the types printed by the original module and capture the values in scope at the theorem. The same 23 standalone proofs then pass at their original positions, including the complete file return.

### SSReflect sections

Run the original ssrnat entry to bring ssrbool and ssrfun into scope. Request the binding inventory for the whole directory in the same run.

```sh
python3 miz3/run_hol_miz3_corpus.py --root . --out /tmp/miz3-ssrnat \
  --profile source/Formal_ineqs/lib/ssrnat.hl --entry-bindings-only \
  --include-binding-directory Formal_ineqs/lib --defer-reader --jobs 2
```

For a closed `Sections.section_proof`, evaluate the original goal and ordered tactics in their recorded OCaml scope. Introduce the named variables and run each source command on the first open goal. Compare the reconstructed goal with the captured theorem before rendering. An `open` inside a module can make a tactic such as `arith_tac` available only inside its source. Use the lexical opens preceding the binding to resolve an unbound occurrence and require the qualified OCaml value to have the identical compiler path. This lets the standalone proof cite `Ssreflect.arith_tac`.

The first ssrnat pass independently reread 357 section proofs in three files. Resolving opened OCaml constructors recovered another 31. Require the compiler's constructor identity to match at the original occurrence in a pattern or expression. All 397 selected proof positions in the resulting three rewritten files passed together when the original ssrnat entry loaded them. Record the returned digest for each rewritten file.

A section can bind the same OCaml name twice, first for the lemma and again after discharge and generalization. Keep the two source positions distinct. In tag `miz3-checked-15209-26a7d73e`, the opt-in observer captures such predecessors only in generated Taylor files ending in `-compiled.hl`. Turning on `MIZ3_OBSERVE_SECTION_PROOFS` in that edition still misses the 33 source positions in the three uncompiled SSReflect files. Require the earlier position in the original binding inventory before using it as a prerequisite. The updated observer captures saturated, three-argument section proof bindings throughout `Formal_ineqs/` by default. Set `MIZ3_OBSERVE_SECTION_PROOFS=0` to disable it. A four-position native ssrfun check distinguishes both initial proof bindings from their finalizers at lines 85, 115, 122 and 126.

For a section proof with free parameters, recover the types by matching the original quotation to the captured HOL statement. Require the instantiated quotation to be alpha-equivalent to that statement. Reconstruct only the named universal introductions before replaying the author’s tactics. For `Sections.finalize_theorem`, the printed proof must cite the earlier proof position. The ordinary reader reads that prerequisite from disk, registers its checked theorem, and verifies the newly introduced quantifiers and implications. The two `Ssrfun.canRL` source positions exercise both steps.

When a section proof has hypotheses, capture the pairs returned by `Sections.section_hyps ()` at that original binding. Introduce each hypothesis from the closed source sequent under its recorded label. Require the resulting theorem to restore every original hypothesis. A module can finalize a theorem and cite that version later in the same OCaml phrase. Preserve each hidden theorem’s original scope during initialization and publish its value alongside visible module bindings in declaration order. In the SSReflect development, the ordinary reader then discharged all 22 remaining proof obligations, including the section assumptions of `Ssrbool.iffLR` and `Ssrfun.bij_inj`.

## Finite case proofs and OCaml justifications

In Miz3, a double colon starts a line comment. When printing OCaml list expressions inside a justification, keep closed list literals and spell construction onto a computed tail as `Stdlib.List.cons`. Protect a cons pattern through the native quoted tactic evaluator. In `100/bertrand.ml`, `PSI_POS` exercises a computed tail and `PSI_UBOUND_1024_LOG` exercises a threefold application of a named theorem rule. Check the generated text in an ordinary process. Running the source OCaml tactic alone does not cover the Miz3 lexer.

Load `100/bertrand.ml` followed by `100/primerecip.ml` for the original two-file recipe. The first set of repairs produced 92 independently checked positions in that recipe. Two finite enumerations in `PSI_LBOUND_3_5` and `THETA_LBOUND_1_2` exceeded the 450-second per-proof limit. Retain the case split when improving the representation of these certificates and compare each result with its original HOL sequent.

The original `GL/tests.ml` is an interactive demonstration. After `GL/make.ml`, the first `e GL_TAC` at line 20 intentionally finds a countermodel. The release corpus includes the checker’s diagnostic and the concrete contents of `the_gl_countermodel` in `native-countermodel.txt` alongside its original log. A run that catches this exception to inspect the subsequent examples must record that intervention.

## Reproducing the linear-arithmetic checks

The pinned `LP_arith/make.ml` benchmarks both `LP_ARITH` and `REAL_ARITH` on two formulas. With the Zarith compatibility module, HOL accepts integer tokens in the certificate. cddlib can return rational coefficients. The supplied transport multiplies the entire Farkas certificate by the least common multiple of its positive denominators. HOL still reconstructs the theorem using the original linear arithmetic code.

With the cddlib development headers and GMP installed, run the following from the root of the checked HOL tree.

```sh
make -C LP_arith
export MIZ3_CDD_CERT="$PWD/LP_arith/cdd_cert"
solver_bin=$(mktemp -d)
install -m 755 miz3/cdd_cert_integer.py "$solver_bin/cdd_cert"
export PATH="$solver_bin:$PATH"
python3 miz3/run_hol_miz3_corpus.py --root . --out /tmp/miz3-lp \
  --profile source/LP_arith/make.ml --entry-bindings-only \
  --include-binding-directory LP_arith --jobs 2 --seconds 2400 --load-seconds 5400
```

In the recorded run the original LP prover and the built-in real-arithmetic prover took 20.73 and 226.35 CPU seconds on `rec_seq`. The separate `test_std` proofs each passed an ordinary read of the written Miz3 text. The checked corpus carries four cddlib input matrices, the rational and integer output vectors, the adapter, and the build provenance under the run’s `cdd/` directory.

### Running several developments

Use independent HOL processes for separate developments. When their first command loads the same prerequisite, use `--shared-first-need` to fork from the completed prerequisite. Add `--follow-first-needs` for an entry that reaches it through a literal first `needs` in another pinned file. For example, `source/Tutorial/Real_analysis.ml` and `source/Tutorial/Linking_external_tools.ml` can share `Library/analysis.ml`. The latter reaches it through `Library/transc.ml`. The producer and the reader each load their own prerequisite. Inspect both roles in `shared-first-need.tsv`. The full tutorial files returned with 8 and 10 original sequents checked respectively.

Count a source load when the native loader returns from that tracked file and its digest matches. A symlink into the pinned tree can denote the same file. An empty theorem inventory for a module with a restricted signature still warrants checking the original source for private lemmas. The public signature of `Formal_ineqs/list/list_conversions.hl` exports conversion functions and hides proved lemmas such as `HD_A_CONS`.

### Checking generated proofs in their original scopes

Check a structured proof in ordinary Miz3 with its default horizon. If a preceding fact breaks a simplifying step, give that step its explicit earlier hypothesis with `by hyp8 from ASM_REWRITE_TAC [...];`. Miz3's `from` clause controls the implicit input to the tactic. The exporter tries this spelling on failed leaves and retains it only after the whole proof passes in both settings. This restored `More_list.LIST_EL_EQ` and all 14 proofs pass in the complete list file.

An embedded proof can cite an earlier theorem in the same module whose original OCaml initializer is still present. Look it up by its earlier binding position in the stock sequent inventory. Pass that lexical OCaml value to the inline reader while the module is being built. A later binding, or a preceding rebinding of another type, must not be captured. The complete floating-point and interval files passed with 18 replacements. The two sign specializations now read `by MESON_TAC, Float_theory.FLOAT_NEG;`.

For large finite case splits, keep the original finite conversion together in its own branch and check its result. The Bertrand and reciprocal-primes entries passed together at all 94 positions, including `PSI_LBOUND_3_5` and `THETA_LBOUND_1_2`. Those two generated proofs still use 953 and 811 lines respectively. Treat their presentation as outstanding work.

### Theorems inside a restricted module signature

Use `--private-module-proofs` on a module source whose public signature hides theorem bindings. For example, run the corpus driver with `--profile source/Formal_ineqs/list/list_conversions.hl --entry-bindings-only --private-module-proofs`. In the producer, OCaml types each explicitly constrained entry module in its original environment. The observer uses the typed binding positions to record private values of kernel type `thm` while the module initializes. Public bindings continue through the ordinary observer. The recorded sequent is the reference for a fresh read of the written Miz3.

The pinned list-conversions module exports conversion functions. Its body contains 30 named theorem values. The native compiler inventory, the independent proof reads, and the complete rewritten file agree on all 30 positions. `List_conversions.ALL_CONS_T'` and `ALL2_CONS_T'` use the assumptions introduced by the original theorem rule when rewriting. When a private composition also changes the numeral representation, Miz3 can first establish the author's inner claim and then apply the original transformation. Run the independent comparison with the full hypothesis list.

When a private module proof refers to an earlier private lemma, match the reference using the compiler's identifier, the byte bounds inside the original initializer and lexical order. The ordinary reader checks the earlier written lemma before using it. The source embedding passes a lexical rule of type `thm -> thm` or `int -> thm -> thm` when the original module is still initializing. A lambda argument belongs to the scope of its typed OCaml binder. The native scope tests include a shadow with the very same HOL sequent as an unrelated visible theorem.

Some upstream articles are interactive error demonstrations. For RichterHilbertAxiomGeometry/error-checking.ml, run the ordinary whole source first to record the first exception. Then evaluate every original phrase in order, record returns and exceptions, independently read the generated successful proofs, and compare the entire rewritten phrase sequence with stock. Preserve the normal source-load failure in the development ledger.

Private theorem-valued components of an OCaml tuple have distinct original positions. Use the typed pattern to find each theorem and retain the initializer's original lexical scope. In a simultaneous nonrecursive let, each initializer sees the preceding environment, and only the body sees all sibling bindings. In Formal_ineqs/arith/arith_float.hl this accounts for twelve previously hidden multiplication components. The checked file also uses two of them in later division bounds.

Open `miz3-reference/original-file-coverage.csv` in the source release to measure progress against the pinned file sizes. The range column counts a tuple initializer once even if it supplies several checked theorems. Files with a parser diagnostic have blank literal-call counts.

When a selected tuple component ends in `let t = ... in prove (goal,t)`, the importer can give that tactic to Miz3's structured printer. It checks that the quotation is independent of the local tactic. In a module, a private theorem can cite an earlier exported value only when the compiler path resolves to the same live HOL theorem. Fresh runs can assign different internal names to invented type variables in a closed theorem. For a simple source alias, the inline proof takes its target from the conclusion of the original earlier binding. The source ledger retains the observed sequent hashes.

A disk report can distinguish an interrupted reader from a proof that returned an error. For example, an early Feuerbach run completed production of 414 metric-space proofs, then ran out of space while creating the reader’s receipt directory. To recover these texts, load the pinned caller chain through the last required complete phrase. The recovery records the lengths and SHA-256 hashes of all four original prefixes in `source-prefixes.json`. Read the previously written bodies with `Miz3_hol_recheck.replay` and compare the full original sequent for each success. Each batch can enter the ledger as soon as its independent receipts are sealed. The separate complete-file check records the digest of the rewritten article after its loader returns.

Some proofs use a private OCaml binding of HOL type `term`, such as the base of a floating-point numeral. The module observer records the actual term when its original initializer returns. The exporter resolves a reference by compiler symbol and source position, including when a later local binding has the same spelling. A printed term can enter the written proof only if parsing it recovers that exact HOL term. The ordinary Miz3 reader then checks the complete theorem against the saved original sequent.

### A theorem rule after a proof

An OCaml initializer such as `(PURE_REWRITE_RULE[NUMERAL] o prove) (goal,tactic)` first proves the quoted statement and then rewrites its numerals. Keep the author's statement as a labeled intermediate claim and apply the rewrite to that fact in the final Miz3 justification. For a rule that also calls `UNDISCH_ALL`, use the original theorem's hypotheses when closing the written proof. Its independent reader restores those hypotheses and compares the full sequent. The regression exercises this in an OCaml environment captured before the importer was loaded.

In `Formal_ineqs/arith/arith_float.hl`, the ordinary reader accepted the written proofs for `FLOAT_LT_TF_00`, `FLOAT_T_LT_0`, `FLOAT_F_GT_0`, `FLOAT_LE_FT_00`, `FLOAT_F_LE_0` and `FLOAT_T_GE_0`. The final justification cites the intermediate claim once.

### Retrying individual original proofs

Use the full binding identifier from `inventory.tsv` to retry an original proof in a long article. Repeat `--binding` for several positions. The ordinary HOL load still evaluates the entire article in order. The exporter selects the requested positions and their proof prerequisites. For example, from the pinned checkout run

```sh
python3 miz3/run_hol_miz3_corpus.py --root . --out /tmp/miz3-float-division \
  --profile source/Formal_ineqs/arith/arith_float.hl --entry-bindings-only \
  --private-module-proofs --ordinary-shared-parent --follow-first-needs \
  --shared-first-need Formal_ineqs/arith/arith_nat.hl --jobs 1 \
  --binding '@binding:Formal_ineqs/arith/arith_float.hl:1406:4:Arith_float.Float_ops.FLOAT_DIV_FF_lo:0'
```

The division-bound run selected the lower and upper bounds for each of FF, FT, TF and TT. The original article had 185 theorem-valued positions. The independent reader checked all eight selected proofs and one prerequisite. A subsequent complete-file load checked all 110 embedded proofs together and returned the rewritten article. Read `profile.json` for the selection, `disk.tsv` for the written-proof receipts, and `returned-files.tsv` for the complete-file digest.

A failed reader handoff leaves a separate `.exit.json` even if the ordinary HOL parent exits before forking. Preserve the producer's archive. A later ordinary reader can use those written proofs, compare each result with the original full sequent, and record its own receipt. Count a position after that comparison succeeds.

### Batches within a large source file

For an article with a long list of theorems, `run_hol_miz3_batches.py` loads the common initial prerequisites once. An observed HOL process then loads the entry and produces proofs. A separate ordinary HOL process loads the same entry and reads the written Miz3. Both processes stay alive across batches. Each completed batch has its own ZIP with the original sequents, proof texts and reader results. A rerun with the same source, runtime and batch size can reuse the sealed batches.

For example, from the pinned HOL Light checkout run

```sh
python3 miz3/run_hol_miz3_batches.py --root . --out /tmp/miz3-combinations \
  --profile 100/combinations --initial-need Library/binomial.ml --batch-size 1 --jobs 1
```

Pass each initial `needs` argument in its original order. The shared loader checks the source syntax and file digests. The two batches in this example reproduce the original sequents for `NUMBER_OF_COMBINATIONS` and `NUMBER_OF_COMBINATIONS_EXPLICIT`. The `disk.tsv` reports can include prerequisite proofs. Count distinct source positions in the correspondence map when measuring coverage.

### Checking eager proofs inside a module

A module can evaluate proofs while defining a function and export only the function. A scan of its final theorem-valued bindings can therefore return zero. Use the HOL parser's original byte offsets to select the eager calls. For the pinned polynomial interval evaluator the two calls are the local definitions of `interval_pos` and `interval_neg` inside `Poly_eval.mk_poly_coeffs`.

```sh
python3 miz3/run_hol_miz3_corpus.py --root "$HOLLIGHT_DIR" --out "$PWD/poly-eval-check" \
  --profile source/Formal_ineqs/trig/poly_eval.hl --entry-bindings-only \
  --local-site Formal_ineqs/trig/poly_eval.hl:3187 \
  --local-site Formal_ineqs/trig/poly_eval.hl:3461 --jobs 1 --seconds 240
```

The original loader records each theorem where the initializer runs. The exporter resolves opened modules at that position and gives earlier local theorem dependencies qualified source selectors. Require `checked` for each selector in the ordinary reader's `disk.tsv`. For this example both bodies also passed in the complete rewritten 15,337-byte original file. For private top-level theorem values inside a signature-constrained module, use `--private-module-proofs`. The complete 56,152-byte `Formal_ineqs/arith/arith_num.hl` passed with 59 embedded bodies, including both results of the multiplication-by-one tuple. Ten of these proofs use a digit equation stored in a theorem array. The exporter applies the primitive HOL definition to its arguments and checks the resulting equation against the observed sequent. The written proof cites the primitive definition by its constant name.

When composing native workers, load the batch driver with `needs "miz3/miz3_hol_driver.ml"`. The driver shares the checker already used by the reader. Reloading the interactive `miz3/make.ml` between these steps resets the checker's timeout and other settings. With a single checker instance all 12 formerly timing-out local proofs in the first Divstep hull theorem passed production and ordinary reading.

### Proofs inside HOL type declarations

Run the original theory driver to capture a literal nonemptiness proof at the point where HOL introduces a new type. For the IEEE developments, use the corpus command below from the root of the checkout.

```sh
python3 miz3/run_hol_miz3_corpus.py --root . --out /tmp/ieee-miz3 \
  --profile IEEE/make --entry-bindings-only --include-binding-directory IEEE --jobs 1 --seconds 240
```

The observer records the proof argument of `new_type_definition` or `new_basic_type_definition` under its original byte position. The source generator leaves the declaration around it. Three ordinary IEEE file reads checked the nonemptiness proofs for the fixed-point, floating-point and IEEE formats through `IEEE/make.ml`. The source map in the release records the exact ranges.

For a long theorem built by successive OCaml `let` bindings, an explicit local site may select the final `prove` as well as its earlier premises. The first 81 proof positions in the definition of `init2stable` in `Divstep/hull_light.ml` passed a source-prefix read through the original driver. The returned theorem had the same kernel sequent as the original `init2stable`. Record the end of the source prefix when reporting a partial-file check.
