# Running the sketch exporter

This worker reads the checked Miz3 edition `miz3-migration-47317`. It verifies each selected proof and sequent hash before replay. A successful replay records the typed goal before and after each native step, local assumptions, lexical scope, theorem citations and unresolved tactic text. The renderer uses hol2mg's mapping registry, generated definitions, statement elaborator and Megalodon printer. The output preserves admitted intermediate claims and the outer theorem admission.

The consolidated index covers all 47,317 checked positions. It records 37,009 checker-accepted positions, including 21,652 proof bodies and 15,357 admitted headers. It includes a typed mapping diagnostic for each of the 10,308 remaining positions. An independent audit matched every accepted row to its original checker input and receipt across 100 public archives. [Coverage index v14](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-index-47317-v14).

The [automated example sketches](generated-examples/) passed the pinned Megalodon checker. The four examples retain all 16 observed argument steps, with 14 local admissions and four outer admissions. The arithmetic proof keeps two existential eliminations and the witness `a + b`. The list proof keeps the predicate definition, empty case and induction step. The singleton proof keeps all five local claims. The `DIV_MONO` output keeps both branches and the sufficient claim in the nonzero branch. Each of the original three examples has a diff against its hand-written reference. Replacing the list induction conclusion with `P seq_nil` fails at `prove`.

The [first Core sketch release](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-core-47317-v1) contains all 2,462 checker-accepted Core positions. The ledger records 1,021 structured sketches, 1,381 direct sketches and 60 header-only fallbacks. The structured sketches retain 6,621 of 6,809 observed argument steps. The first replay took 519 seconds at approximately 523 MiB peak RSS. The full Core verification took 410 seconds at approximately 163 MiB peak RSS.

The [second Core sketch release](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-core-47317-v2) adds proof bodies for 56 former header-only rows. It includes 1,038 structured and 1,420 direct sketches, with four header-only fallbacks. The structured sketches retain 6,725 of 6,897 observed argument steps.

The [Vectors sketch release](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-vectors-47317-v1) contains all 1,166 checker-accepted positions in `Multivariate/vectors.ml`. It includes 552 structured sketches, 593 direct sketches, 21 header-only fallbacks and the exact typed profile used to generate definitions. The structured sketches retain 4,200 of 4,233 observed steps.

The [Calc_real sketch release](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-calc-real-47317-v1) contains all 66 checker-accepted positions, with 48 structured and 18 direct sketches. The structured sketches retain all 1,455 observed steps. The renderer introduces the native hypotheses of open sequents before showing the proof body. The `STEP_EXP_2` sketch records three such hypotheses and the corresponding saved tactic justification.

The [selected libraries release](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-library-sample-47317-v1) contains 769 checker-accepted positions from 11 source files. It includes 199 structured and 570 direct sketches. The structured sketches retain 1,085 of 1,104 observed steps.

The [Standard library release](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-standard-47317-v1) covers 1,581 additional original source positions. Megalodon accepted 1,362, including 258 structured sketches, 165 direct sketches and 939 header-only fallbacks. The ledger gives a typed mapping diagnostic for each of the 219 remaining positions.

The [Metric sketch release](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-metric-47317-v1) contains all 2,462 checker-accepted positions, with 1,409 structured sketches, 581 direct sketches and 472 header-only fallbacks. The structured sketches retain 20,921 of 20,965 observed steps.

The [Algebra sketch release](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-algebra-47317-v1) covers 3,269 ring and group theory positions. Megalodon accepted 3,182, including 915 structured sketches, 643 direct sketches and 1,624 header-only fallbacks. The definition diagnostics trace 86 of the 87 remaining mappings to the HOL `iterato` specification.

The second Algebra release adds 1,551 checked proof bodies. It contains 1,799 structured sketches, 1,310 direct sketches and 73 header-only fallbacks. [Algebra v2](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-algebra-47317-v2).

The Algebra supplement checks all 87 remaining positions. The compiler generates the ordered iteration definition from the original kernel choice specification and applies a chosen function through its native graph. Together, the two releases cover all 3,269 ring and group theory positions. [Algebra mapping supplement](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-algebra-mapping-47317-v1).

The [Words sketch release](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-words-47317-v1) includes all 858 checker-accepted positions, with 434 structured sketches, 417 direct sketches and seven header-only fallbacks after source timeouts. The exact typed profile includes the original `word` construction.

The [second Words release](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-words-47317-v2) recovered all seven remaining proof bodies. It contains 441 structured and 417 direct sketches, retaining 3,246 of 3,253 observed argument steps.

The [Topology sketch release](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-topology-47317-v1) includes all 2,445 checker-accepted positions, with 897 structured sketches, 393 direct sketches and 1,155 header-only fallbacks. The structured sketches retain 12,013 of 12,051 observed argument steps.

The [second Topology release](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-topology-47317-v2) adds 848 proof bodies. It contains 1,421 structured sketches, 717 direct sketches and 307 header-only fallbacks. The structured sketches retain 18,684 of 18,734 observed steps.

Megalodon accepted 9,726 positions in the restored Realanalysis and Fourier context, including 191 structured sketches and 64 direct sketches. The other accepted positions have header-only sketches. The ledger also records 304 mapping diagnostics. [Realanalysis sketch release](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-realanalysis-47317-v1).

The Core mapping expansion includes 4,076 checker-accepted source positions with exact large numeral rendering and a 2 GB checker limit. It includes 136 structured sketches and 128 direct sketches. [Additional Core-mapped sketch release](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-core-extended-47317-v1).

The second Metric release contains all 2,462 checker-accepted positions, with 1,461 structured sketches, 624 direct sketches and 377 header-only fallbacks. The structured sketches retain 21,109 of 21,153 observed steps. [Metric v2](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-metric-47317-v2).

Paths contains all 1,038 checker-accepted positions, with 273 structured sketches, 141 direct sketches and 624 header-only fallbacks. [Paths v1](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-paths-47317-v1).

The first consolidated ledger verifies each of the 47,317 checked source selectors and links 23,375 accepted positions to their public ZIPs and exact checker inputs. [Coverage index v1](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-index-47317-v1).

The second ledger links 27,421 accepted positions to their checker inputs. It records 7,686 structured sketches, 6,124 direct sketches and 13,611 header-only fallbacks. [Coverage index v2](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-index-47317-v2).

Probability includes 1,866 checker-accepted positions, with six structured sketches in the first source-reader snapshot. Its typed profile includes the original probability-space definitions and the original Fourier prefix. [Probability v1](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-probability-47317-v1).

The elliptic-curve and number-theory release includes 246 checker-accepted headers from the original Algebra typed profile. [Elliptic curves v1](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-elliptic-curves-47317-v1).

The third coverage ledger links 30,738 distinct accepted positions to their checker inputs, including 14,226 with proof bodies. It incorporates both Probability releases, elliptic curves, more Core-mapped proof bodies and both Richter releases. [Coverage index v3](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-index-47317-v3).

The additional Probability release includes 113 new proof bodies and 76 additional checked headers. The structured sketches retain all 1,731 observed steps. [Probability proof-body supplement](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-probability-bodies-47317-v1).

Richter Topology contains 407 accepted headers. The original `from_topology.ml` run then recovered 894 reached scopes before a loader failure. All 894 passed the checker, including 81 with bodies. The release includes the original typed profile, loader evidence and an inventory of 387 positions whose lexical scope was unavailable from that run. [Richter Topology](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-richter-topology-47317-v1) · [Richter applications of topology](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-richter-from-topology-47317-v1).

The Richter supplement includes an additional 812 checked bodies and the exact `net_tybij` witness header. Together, the two releases cover all 893 captured proof trees. [Richter proof-body supplement](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-richter-bodies-47317-v1).

After the original `from_topology.ml` loader failure, the isolated compatibility replay applied the three published width-preserving source edits. The complete typed context passes all 388 newly selected positions, including 373 previous mapping gaps. All 1,281 baseline `from_topology.ml` positions now have accepted statements across the Richter editions. [Completed Richter context](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-richter-compatibility-47317-v1).

All 273 captured Probability proof trees passed across the three releases. The final snapshot adds 154 bodies and records the reader time limit. [Final Probability reader snapshot](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-probability-captured-47317-v1).

The witness refinement release checks 97 updated structured proofs and retains all 2,523 observed steps, including 169 recovered steps. [Witness and term refinements](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-witnesses-47317-v1).

Fieldtheory contains all 343 checker-accepted positions, with 146 structured bodies, 108 direct bodies and 89 admitted headers. Its structured sketches retain all 2,214 observed steps. [Fieldtheory sketch release](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-fieldtheory-47317-v1).

The warm HOL Light captures add 572 proof bodies to positions previously published as headers. The two archives include the original typed proof sidecars and actual checker inputs and logs. [Native proof-body supplement](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-native-proof-bodies-47317-v1).

The second warm capture supplement adds 739 proof bodies across Determinants, Prime, Jordan, and shorter developments. It retains 4,304 of 4,309 observed structured steps. [Second native proof-body supplement](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-native-proof-bodies-47317-v2).

The third warm capture supplement adds 564 proof bodies from Matroids, Multivariate Misc, Pocklington, and related developments. Together with two refinements, the sketches retain all 3,371 observed structured steps. [Third native proof-body supplement](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-native-proof-bodies-47317-v3).

Carleson's final snapshot checks all 279 newly captured bodies. All 497 captured proof trees now have checked Megalodon bodies across the three releases. Its archive includes the exact typed context and the native reader's elapsed time-limit record. [Final Carleson reader snapshot](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-carleson-captured-47317-v1).

The final Fieldtheory snapshot adds 78 checked bodies, with all 1,063 observed steps retained. The companion Ringtheory archive restores six steps involving partially applied conditionals. [Fieldtheory and Ringtheory proof-body supplement](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-fieldtheory-captured-47317-v1).

The Rqe and Polynomial archives cover 430 accepted positions, including 359 proof bodies. The source receipt identifies the ordinary pinned `Rqe/make.ml` load that produced the typed profile. [Rqe and Polynomial](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-rqe-polynomial-47317-v1) · [Finite datatype supplement](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-rqe-finite-datatypes-47317-v1).

Unity now has proof bodies for all 336 selected statements and retains all 1,653 observed proof steps. The first release records the ordinary pinned `Unity/make.ml` load. The supplement captures `LEADSTO_cor14` in its archived loader order beginning with `Examples/hol88.ml`. [Unity sketch release](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-unity-47317-v1) · [Unity HOL88 proof body](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-unity-hol88-47317-v1).

Geometric Algebra, Clifford and Binary cover 282 accepted selections, including 156 bodies and 1,224 retained source steps. The edition uses the exact original profile loaded through `Geometric_Algebra/geometricalgebra.ml`, including the five pseudodimension subtype definitions. [Geometric Algebra sketch release](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-geometric-algebra-47317-v1).

Jordan covers 1,262 accepted positions, including 620 bodies and all 5,885 observed proof steps. The native receipt verifies the original driver prefix and the later loads of `Jordan/metric_spaces.ml` and `Jordan/jordan_curve_theorem.ml`. It also identifies the earlier standalone proof-reader failure at `REAL_PROP_LT_SQRT`. [Jordan sketch release](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-jordan-47317-v1).

The additional Jordan reader loaded both original files from the same verified checkpoint prefix. It compared 57 typed sequents with the exact archived originals before the 2,558-second run limit. Megalodon accepted all 57 bodies, with 52 structured and five direct sketches retaining all 1,404 observed steps. The remaining 507 selected positions in this reader run have no new typed proof capture. The supplements contain the original typed profile, checker inputs, source receipts and replay drivers. [Jordan bodies v1](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-jordan-native-bodies-47317-v1) · [Jordan bodies v2](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-jordan-native-bodies-47317-v2) · [Jordan bodies v3](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-jordan-native-bodies-47317-v3).

The ordinary `Arithmetic/make.ml` profile covers seven selected source files. Megalodon accepts 33 of the 366 selections, including 31 bodies with 292 observed steps. The remaining rows identify the typed mapping gaps, chiefly the recursive `form` and `term` datatypes. [Arithmetic sketch release](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-arithmetic-47317-v1).

## Reproduce the examples and Core run

Prepare the pinned hol2mg and Megalodon checkouts using [the handoff](README.md#reproduce-the-three-examples). Set `HOL_HOST` to a built stock HOL Light checkout at `433477862bb90b328a593e012e09390e99b2439b`. Use the OCaml library paths needed by that build. Set `CORPUS` to the checked edition ZIP, and choose a durable working directory in `MEGALODON_WORK`. `HOL2MG` is a private checkout because the build applies the small patch in this directory.

```bash
export TMPDIR="$MEGALODON_WORK/tmp"
mkdir -p "$TMPDIR"
GUIDE="$PWD/handoff/megalodon"
python3 "$GUIDE/replay_archive.py" --host "$HOL_HOST" --corpus "$CORPUS" \
  --out "$MEGALODON_WORK/examples" --jobs 3 \
  --selector @binding:arith.ml:542:4:LE_ADD2:0 \
  --selector @binding:lists.ml:170:4:REVERSE_REVERSE:0 \
  --selector @binding:sets.ml:3858:4:LIST_OF_SET_SING:0 \
  --selector @binding:arith.ml:1351:4:DIV_MONO:0
python3 "$GUIDE/render_edition.py" --hol2mg "$HOL2MG" --megalodon "$MEGALODON_ROOT" \
  --input "$MEGALODON_WORK/examples" --out "$MEGALODON_WORK/examples-edition"
python3 "$GUIDE/replay_archive.py" --host "$HOL_HOST" --corpus "$CORPUS" \
  --out "$MEGALODON_WORK/core" --core --jobs 3 --seconds 12
python3 "$GUIDE/render_edition.py" --hol2mg "$HOL2MG" --megalodon "$MEGALODON_ROOT" \
  --input "$MEGALODON_WORK/core" --out "$MEGALODON_WORK/core-edition"
```

`MEGALODON_ROOT` names the checker checkout containing `bin/megalodon`. The example replay took 124 seconds, including the stock HOL bootstrap, at 351 MiB peak RSS. The combined checker accepted the four examples in one run with approximately 135 MiB peak RSS.

The first Core replay recovered `REAL_NOT_LT` in the historical source scope. If it times out on the first pass, replay that selector with `--source-scope --seconds 30` in a separate directory and add that directory with a second `--input` to the render command. To reproduce the three negative controls, run `check_generated.py` with the same tool checkouts and `--examples "$MEGALODON_WORK/examples-edition"`. It checks a wrong proof goal, an unbound local variable, and a changed public statement.

## Replay a development

The archive replay can load an ordered sequence with repeated `--load` arguments, and `--source-scope` restores the observed source parser and theorem bindings. For a larger edition, stage the verified proof corpus, then run one source observer and fork isolated contexts using the loads recorded in its archived profile receipts.

```bash
python3 "$GUIDE/replay_archive.py" --host "$HOL_HOST" --corpus "$CORPUS" \
  --out "$MEGALODON_WORK/full" --prepare-only
python3 "$GUIDE/warm_replay.py" --host "$HOL_HOST" --corpus "$CORPUS" \
  --out "$MEGALODON_WORK/full" --context-jobs 3
```

`traces/` contains the typed proof tree and source replay receipt for each completed selector. The warm replay also records the context schedule, ordered load commands, source diagnostics and sampled RSS. Use `--only` to give selected source files their own run. `--hol2mg` records the typed statements and definitions of the selected files or the major developments in a full run. Each profile is published to its run directory after the export completes.

`--skeleton` asks the native reader to resolve the mathematical steps while reusing the checked archive for opaque justifications. It still compares the full typed sequent with the exact archived sequent. The ledger records `archive_checked` when the skeleton resolves and `checked` when an ordinary kernel replay returns. The four reference cases produced identical typed goals, claims and assumptions in both modes. `--skeleton-batch 12` shares one fork for up to twelve skeleton reads. Positions without a completed trace retry in their own fork. The reader records byte ranges where its original step text matches the saved quote. Range offsets are relative to the archived proof in the standalone reader and to the inline quotation in the embedded reader.

The batched reader matched 201 individually captured JSON traces byte for byte, including 186 original Integer positions, the four reference fixtures and eleven Calc_real positions. The Calc_real check included a stale timeout receipt, which the reader replaced after completing its trace.

Eta reduction follows the lexical target binders. This preserves graph-to-function coercions when the same variable spelling also occurs as a meta-function in another branch. Both affected Metric proofs and the seven reader controls passed after this change.

Witness steps follow the goal recorded by the native reader. If an earlier source step left the target checker at a different goal, the renderer keeps the witness in a local conditional claim with its recorded assumptions. The four reference fixtures and four Core controls passed with all 78 observed steps retained.

A local claim for a source `let` preserves the native goal's binder even when the outer statement has simplified it away. The claim keeps the source goal's recorded assumptions. `DIMINDEX_NONZERO` and `HAS_SIZE_FINITE_IMAGE` retain their full proof bodies, with all six observed steps accepted across the two controls.

HOL set comprehensions without bound variables become conditional singletons. The checker accepted the `RING_SPAN_FINITE` control with all 31 observed steps.

A partially applied HOL conditional receives its missing arguments as typed lambdas, then follows the ordinary conditional translation. The three Ringtheory controls retained all 65 observed steps, including six that previously lacked a mapping.

A registered constant mapping takes precedence only when its type scheme matches the original declaration. This lets the sketch translator elaborate the exported real polynomial `order` even when the registry contains the natural-number multiplicative `order`. The exact exported inequality definition from Rqe also receives a readable target name. All 26 focused sketches passed with 290 of 290 observed steps retained.

Symbolic constants and subtype names receive valid target identifiers from the original declarations. The generated definitions preserve their original dependency ordering and avoid clashes with names already in the checker context.

For an original type represented by a total bijection, the renderer checks both typed inverse equations before using the representation carrier. The generated `graph_t` carrier records the two original HOL Light theorem hashes.

The renderer uses the original definitions of `GSPEC` and `SETSPEC` for general predicate arguments, including partial application. Conventional comprehensions retain their compact notation. All 16 steps of `IN_ELIM_THM` passed. [General set specification](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-set-specification-47317-v1).

For a parameter-free datatype with nullary constructors, the renderer checks the exact exported induction and recursion theorems before assigning distinct finite representatives. The Rqe `sign` carrier preserves all five original constructors. A control that dropped `Unknown` from the declaration kept the missing carrier diagnostic.

HOL types are inhabited. An unused universal binder whose local type has no carrier can therefore be dropped without selecting a carrier. The original source term and binder remain in the typed proof sidecar.

When a standalone local claim uses a fresh HOL type variable, the renderer introduces a local nonempty carrier for it. The claim keeps the source assumptions that use that carrier. The scoped carriers and transitive-closure refinements retain all 242 recorded steps across ten original proofs. [Proof-local refinements](https://github.com/JUrban/hol-light-miz3/releases/tag/megalodon-sketch-local-carriers-47317-v1).

Large HOL numerals use exact native binary arithmetic. This keeps the printed decimal operands small because the Megalodon checker expands decimal numerals to unary successor terms. The Bernoulli control retained the exact value `91409924241424243424241924242500` and passed Megalodon.

For source scopes that rely on lexical OCaml values from the original reader call, use `replay_inline.py` with the staged archive directory as `--input`, an exact source loader sequence as `--load`, and the target files as `--expect`. It verifies each embedded proof quote against the archive before recording its typed tree. Both complete quotations and abbreviated blocks were checked with this observer. `replay_checkpoint.py` can reuse a saved original dependency prefix after verifying its receipt chain and original driver bytes. Run it with the original dependency filenames in order, the checkpoint identity's startup snapshot, and the staged verified proof archive. Repeat `--load` to supply the original loader sequence from the restored prefix and repeat `--source-file` for any proof files it loads. `--export-loaded` exports the typed translation context already present in an attested checkpoint. With repeated `--load` arguments, it exports the context after those original files have loaded. The cold `warm_replay.py` path uses the same archived loads.

`--capture-partial` lets a checkpoint replay record the source scopes it observed before a later original loader failure. The run records that failure beside its active source context and in the receipts for the affected positions. It reports an absent scope in an already reached source region as a source context failure.

For the Jordan supplements, use the `jordan-before-metric_spaces` checkpoint and its attested startup snapshot. Pass the original dependency sequence from its `derived.json` as repeated `--needs` arguments, then pass `Jordan/metric_spaces.ml` and `Jordan/jordan_curve_theorem.ml` in order with both `--load` and `--source-file`. The native reader used `--skeleton --skeleton-batch 12 --proof-seconds 10 --capture-partial --seconds 2558`. The supplements include the borrowed-checkpoint receipt, the generated OCaml replay driver, the exact typed translation profile and a ledger of selected proofs. The last archive includes the native time-limit receipt.

Use `--compatibility-repairs` with the archived source compatibility receipt when the original context needs a recorded loader repair. The reader verifies both source hashes and applies edits that preserve byte width and line count in a private source overlay. The typed proof capture still compares the full archived sequent. The edition preserves the repair receipt with the other loader evidence.

`render_edition.py` writes individual sketches, accepted shards by original HOL path, the native checker context, actual checked inputs and diagnostics, and one ledger row per input selector. `summary.json` records checker, mapping, source and exporter identities, wall time, source bytes, retained steps and admissions. The ledger reports the native proof status from the pinned target manifest independently of sketch acceptance. It identifies header-only fallbacks and missing local steps explicitly. For context-specific mappings use the profile's ordered `profiles/*.json` settings and its typed export via `--profile` and `--export`.

Use `--translate-seconds` to retry selected proof trees that exceeded the default ten-second translation limit. Megalodon's checker time limit remains independently configurable with `--check-seconds`.

Each checker process inherits a virtual address-space limit through `prlimit`. The default limit is 2 GB. Set `--check-memory-gb` to choose a limit between 1 and 8 GB and use `--check-jobs` to set the number of simultaneous checker processes. The ledger records the actual command and limit.

`--selectors` limits a render to one source cohort. `--source-host` limits a typed profile to original files whose byte digests appear in its actual load receipts. `--probe-statements` translates the archived sequents for selectors whose typed proof traces are pending. `--allow-signature-variants` permits a fresh theorem name when the typed profile sequent agrees with the archive and the translator produces a different native signature. The ledger records the earlier statement and the regenerated form.

`package_edition.py` bundles the printed sketches, exact checker inputs and receipts, and optional source traces. Pass `--traces` once for each directory providing typed traces. The packager verifies the trace hash recorded in the ledger and checks that every accepted fragment appears in its recorded Megalodon input. It also checks the hashes of available original loader evidence before putting that evidence in `source/`. `merge_ledgers.py` joins multiple editions by selector, proof hash and sequent hash. Pass `--source` for each native reader run whose receipts should also appear in the ledger, including incomplete source runs with a specific diagnostic.

`package_index.py` verifies the consolidated ledger against the complete named source edition. Repeat `--release INPUT_SET ZIP RECEIPT` for the published sketch ZIPs referenced by its accepted positions. The packager compares each accepted row with its archived ledger entry and confirms that the named fragment, checker input and log exist. The index records the verified download and exact checker path for each published result.
