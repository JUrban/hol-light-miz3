# Moving the HOL Light to Miz3 import

Start here on the new machine. The checked tree is for reading the exported proofs at their original file positions. Run the exporter against a separate checkout of John Harrison’s original source. Both trees and every byte offset in this handoff refer to HOL Light commit `433477862bb90b328a593e012e09390e99b2439b`.

See the [migration report](handoff/REPORT.md) for audited coverage, proof automation, and typing measurements.

Editions carrying `miz3-reference/importer-runtime.json` identify the bundled importer commit and the SHA-256 of every runtime source. The edition audit checks those bytes against the native regression receipt and validates the accompanying transcript.

When a full original-context replay allocates different numeric names for invented type variables in a closed sequent, the edition keeps the exact sequent from the new independent check. `prior_original_sequent_digests` in the correspondence ledger links earlier byte representations to independently checked proof archive entries. The edition audit checks that the variable renumbering is bijective and that every other serialized atom is identical.

## Migration checkpoint

The Jordan file ledger links all 36 rejected embeddings to their original checker transcript, source candidate, independent proofs and serialized HOL sequents. The archived probe evaluated 707 candidate replacements. It matched 671 sequents and executed the original HOL proof at each rejected position.

```sh
python3 handoff/replay_jordan_source_rejections.py \
  --stock /path/to/built-stock-hol-light --source hol-light-miz3-source-release.zip \
  --out jordan-source-rejections
```

Use `--prepare-only` to write the probe for a saved original Jordan driver prefix. Run `inline/probe.ml` in that session, save the transcript to `native.log` in the output directory, and use `--verify-only` to check the receipts against the archive.

The original `Rqe/examples.ml` load exceeded its two-hour budget. The file ledger links that attempt and a separate 120-second run of the pinned source with the observer absent. The theorem at line 1387 has one exact source-window check. Reproduce the successful check with a built stock checkout and the extracted source ZIP.

```sh
python3 miz3/verify_miz3_sources.py --host /path/to/built-stock-hol-light \
  --tree /path/to/extracted/hol-light --runtime /path/to/extracted/hol-light \
  --load Rqe/make.ml --load Rqe/examples.ml --source-window 37659 37975 \
  --step-seconds 420 --out rqe-examples-window
```

The checked corpus carries exact original sequents and replay scripts for the Formal Inequalities computed examples. The portable runner checks the source bytes, the original verifier driver prefix, each returned theorem and the original source outcome. The default float-data run reproduces the log-directory error after its first theorem. The stock logging option lets the original file return all three theorem components. [Portable replay receipt](handoff/evidence/computed-example-portable-replay.json)

```sh
python3 handoff/replay_computed_examples.py \
  --stock /path/to/built-stock-hol-light --corpus hol-light-miz3-checked-corpus.zip \
  --file Formal_ineqs/tests/float_data.hl --float-log --out float-data-replay
```

Use `--prepare-only` to write the driver for a restored original HOL session. Load `native-reproduction.ml` and save the session transcript as `native.log` in the output directory. Run the same command with `--verify-only` to compare the resulting sequents and source outcome to the corpus.

The original parser identifies `Multivariate/make.ml` and `Multivariate/make_complex.ml` as ordered dependency loaders with 22 and 29 file commands. Their ledger entries list each original command and whether the rewritten dependency has returned in its original context. The driver plans preserve the full order for an uninterrupted replay. [Original Multivariate driver plans](handoff/evidence/multivariate-ordered-loaders.json)

When extending an edition, keep its audited file evidence ledger beside the source and corpus ZIPs. The next ledger checks the original file and call digests and keeps exact parser positions whose proof or attempt is still in the corpus.

Run the edition audit with the companion file evidence ledger to check the published links from retained calls to the archived proof, compiler, or original loader records. Download the source, checked corpus, and ledger from the same edition linked in the [migration report](handoff/REPORT.md). The strict audit checks the complete original sequent inventory and context evidence for all 677 files. Add `--state` with the restored checkpoint directory to check the saved replay commands and runtime files as well.

```sh
python3 handoff/audit_edition.py --stock /path/to/stock-hol-light \
  --source hol-light-miz3-source-release.zip --corpus hol-light-miz3-checked-corpus.zip \
  --ledger /path/to/hol-light-miz3-file-evidence-EDITION.jsonl.gz --require-original-inventories
```

Pass the supplemental parser spans to `--evidence-spans` when producing the file ledger. They link exact original calls in Divstep, Paths, Convex, Topology, and Apéry to existing original-sequent receipts and archived attempts. The Divstep row for `latticetheorem` identifies the final local proof whose result is returned unchanged by the enclosing binding. Regenerate the spans with the pinned HOL parser using `Miz3_source_spans.write` on the original files listed in the table. [Supplemental parser spans](handoff/evidence/retained-call-exact-spans.tsv)

The original-prefix proof reader verifies the pinned source bytes and prefix before loading HOL. It reads the saved Miz3 texts with the archived reader and compares each complete sequent. Set `ARCHIVE` to the archive recorded for all twelve Cross124 finite bases. [Original-prefix proof reader](handoff/replay_original_prefix_proofs.py) · [Complete finite-base receipts](handoff/evidence/fifteen-cross124-complete-finite-base-checks.json)

```sh
python3 handoff/replay_original_prefix_proofs.py --stock /path/to/built-stock-hol-light \
  --state "$STATE" --archive "$ARCHIVE" --out cross124-replay
```

Use `--prepare-only` to write the driver for a HOL session that has loaded the recorded prerequisites and is at the start of the source file. Load `native-reproduction.ml`, save the transcript to `native.log` in the output directory, and use `--verify-only` to check the resulting receipts.

Checkpoint part `native-142.zip` preserves the Integration timeout retry, including 22 exact automatic recoveries. [Replay evidence](handoff/evidence/integration-original-timeout-recoveries.json)

Checkpoint part `native-139.zip` preserves the arithmetic bootstrap initializers, the Functionspaces existence witnesses, and the original integer automation replay. [Replay evidence](handoff/evidence/bootstrap-and-specification-witnesses.json)

Checkpoint part `native-138.zip` preserves 175 automatic exports from the original transcendental e article and the successful 310-sequent Functionspaces replay with its earlier diagnostic. The compiler probe also records the types and exact source ranges of ten retained proof calls in integer arithmetic and the original inequalities driver. Eleven further generator receipts link to the original Tutorial and Jordan sessions. [Compiler probe](handoff/probe_generator_types.ml) · [Replay evidence](handoff/evidence/transcendental-e-original-sequents.json)

The [portable bootstrap replay](handoff/replay_bootstrap_edition.py) uses a built stock checkout, the [source ZIP](https://github.com/JUrban/hol-light-miz3/releases/download/miz3-migration-47406-core-arith-through-grobner-original-bootstrap/hol-light-miz3-source-release.zip), and the [archived checker modules](handoff/evidence/original-bootstrap-checkers.zip). A fresh replay matched all 317 sequents at their original positions in Canon and the five arithmetic bootstrap files.

```sh
python3 handoff/replay_bootstrap_edition.py \
  --stock /path/to/built-stock-hol-light --source hol-light-miz3-source-release.zip \
  --runtime handoff/evidence/original-bootstrap-checkers.zip --out bootstrap-replay
```

Checkpoint part `native-137.zip` preserves the automatic initializer inside `holds` in `GL/modal.ml`. All 20 rewritten sequents matched following the original `GL/make.ml` prefix.

Checkpoint part `native-136.zip` preserves automatic Geometry, complex arithmetic, and Quaternion proofs. The [replay records](handoff/evidence/core-geometry-complexes-quaternion-replays.json) also link five complete rechecks at their original bootstrap positions.

Checkpoint part `native-135.zip` preserves 20 Paths proofs and three Canon initializer proofs. The [replay records](handoff/evidence/paths-and-canon-replays.json) identify the exact original dependencies and the complete revised source returns.

Checkpoint part `native-134.zip` preserves 18 automatic Apéry suffix exports and their exact ordinary sequents along with the Edwards448 reader timeout. The [Apéry source replay](handoff/evidence/apery-automatic-suffix-replay.json) checks every selected suffix position at its original boundary.

Checkpoint part `native-133.zip` preserves the independently checked Miz3 boundary certificate for Apéry. The [replay record](handoff/evidence/apery-boundary-certificate.json) identifies the original HOL sequent and the completed rewritten suffix through the final irrationality theorem.

Checkpoint part `native-132.zip` preserves 21 Cubedissection proofs, eight Gamma proofs inside composition arguments, and four Machin conversion initializers. The [replay records](handoff/evidence/cubedissection-gamma-and-machin-replays.json) identify the original order and full-file checks.

Checkpoint part `native-131.zip` preserves the automated Vectors and Wilf-Zeilberger replays. The [replay records](handoff/evidence/vectors-and-wz-replays.json) identify the exact original loading order, proof provenance, and typing changes.

Checkpoint part `native-130.zip` preserves the Integer, Products, Permutations, and Wellordering automatic exports. Their [replay records](handoff/evidence/library-original-sequent-renumbering.json) link 120 generated type-number changes to the earlier and current original sequents.

Checkpoint part `native-129.zip` preserves the automatic Words re-export, all 18 Morley proofs, and six Gamma initializer proofs and five arithmetic initializer proofs. The [replay records](handoff/evidence/words-morley-and-gamma-replays.json) link the independent checks, whole-file replays, and typing measurements.

Checkpoint part `native-128.zip` preserves the local proof exports in `define.ml`, `int.ml`, `ind_types.ml`, `lists.ml`, Homology, and Padics, and the ranked typing re-exports in real calculation, Polylog, and Four Squares. The [replay records](handoff/evidence/core-homology-and-typing-replays.json) link the original-context checks and annotation counts.

Checkpoint part `native-127.zip` preserves the eight Metric proofs recovered from timeouts and the automatic Cardinality re-export, plus the split Sylvester proof in Topology. The [replay records](handoff/evidence/metric-and-card-original-replays.json) give the complete original-file checks, proof counts, provenance, and typing changes.

Checkpoint part `native-126.zip` preserves six automatic Taylor initializer proofs and seven independent Topology printer checks. It also retains the interrupted complete Topology and Homology replays and the expanded-stack original Apéry control. The [replay records](handoff/evidence/eager-taylor-and-replay-diagnostics.json) identify the exact proof and source receipts.

Checkpoint part `native-125.zip` preserves the two automatic Taylor exports, the comparison of the two local-site batch behaviors, six retained Taylor proof-generator records, and the original Apéry control run. The [replay records](handoff/evidence/taylor-theorem-expression-and-local-batch-replay.json) give the original source receipts, provenance, and diagnostic outcomes.

Checkpoint part `native-124.zip` preserves the automatic exports and original sequents for the ranked Gamma and PNT proofs, plus the failed complete Apéry recheck. The [replay records](handoff/evidence/gamma-and-pnt-ranked-typing-replays.json) identify the exact rewritten source receipts and the Apéry process exit after 47 matched sequents.

Checkpoint part `native-123.zip` preserves seven automatic Topology proofs and their independently matched HOL sequents. Six smaller proofs were installed and all 2,443 embedded sequents matched during the complete original-file replay. The [ranked typing comparison](handoff/evidence/topology-ranked-typing-replay.json) records the six changes and the automatic candidate for the manually edited homeomorphism theorem.

Checkpoint part `native-122.zip` preserves seven independently checked proofs recovered from saved Gamma and PNT exports, eight automatically generated quaternion calculation proofs, and 23 native multivariate Taylor proofs. It includes the Cubedissection checker compilation probe with a larger native stack. The [Apéry replay receipt](handoff/evidence/apery-sigma-original-context-direct-replay.json) records the successful repeat through `SIGMA_DEF`.

Checkpoint part `native-121.zip` preserves the Jacobian addition proof, the 15 automatically produced Mangoldt proofs, the independently checked Mertens proof, and 502 proofs through the end of the original Probability driver. It includes the 14 new quaternion initializer proofs, two less heavily typed Probability proofs, the smaller `REAL_NON_MONOTONE` proof, and 88 Three Squares proofs. It retains the original Mangoldt reader crash and the unsuccessful Fifteen Theorem retries. The [Jacobian replay receipt](handoff/evidence/jacobian-add-replay.json) links the type-count comparison and complete source recheck.

[Checkpoint part `native-120.zip`](handoff/checkpoint/native-120.zip) preserves the 32 automatically generated Buffon proofs and their independently matched HOL sequents. The 45,555-proof edition contains the complete rewritten-file recheck under the original Probability driver.

Checkpoint part `native-119.zip` preserves the independent check of `WEIERSTRASS_ADD_ASSOC` and four original runtime theorem-generator records. The [Weierstrass replay receipt](handoff/evidence/weierstrass-add-assoc-replay.json) links the type-count comparison and complete source recheck.

Checkpoint part `native-118.zip` preserves six earlier producer archives used to recover automation evidence for 936 published proofs. The [archive comparison](handoff/evidence/provenance-confirmation-45489.json) records the exact proof and sequent matches.

Checkpoint part `native-117.zip` preserves two independently checked Jordan proofs from the original driver prefix before `float.ml`. It also preserves three isolated attempts at the remaining Dirichlet proofs.

Checkpoint part `native-116.zip` preserves 728 independently checked Probability proofs through the original driver boundary after `characteristic_functions.ml`. It contains 339 proofs in the martingale convergence file and 389 in the characteristic functions file. Their complete rewritten-file recheck is tracked separately.

Checkpoint part `native-115.zip` preserves the earlier importer run on the same 31 Jordan proof positions, using the same original driver prefix. It also retains a Morley attempt that failed while compiling checker support in its restored process.

Checkpoint part `native-114.zip` preserves 31 independently checked proofs from literal applications of a local proof function in `Jordan/tactics_ext2.ml`. Its driver prefix identifies the original loading context. It records the source range and ordinary HOL signature of the runtime `dropq_conv` proof that remains in the article. The [fixed-target comparison](handoff/evidence/jordan-local-prover-export-comparison.json) uses the runs from both checkpoints.

Checkpoint part `native-113.zip` preserves 15 native Jordan proofs evaluated while building the tactic and conversion initializers in `tactics_ext2.ml`. Its saved driver prefix reproduces the original context. The same part retains three more recorded Morley attempts, including the original load that returned before dynamic lookup of theorem names failed.

Checkpoint part `native-112.zip` preserves the partial-batch reproduction for `Library/calc_real.ml`. The earlier observer found three of five selected positions. All three passed independent checking. The two missing selectors are recorded in the run profile. The part also records the original HOL signature and source range for the runtime square-root proof that remains in the file.

Checkpoint part `native-111.zip` preserves the independently checked proof in Cooper’s rewrite rule list and five more native proofs in `Library/calc_real.ml`. It includes the earlier attempt on the same five real-calculation targets and the Cubedissection run that returned from the original source before the importer exited. `handoff/score_export_runs.py` compares the raw profile archives by selected original proof position, including missing targets. The [real-calculation comparison](handoff/evidence/calc-real-export-comparison.json) includes the complete rewritten-file checks for the five successful exports.

Checkpoint part `native-110.zip` preserves six independently checked Dirichlet proofs from two exact original prefixes. It records three Morley exporter attempts from separate restorations of the original dependencies, including the attempts where the ordinary source returned before exporter startup failed.

Checkpoint part `native-109.zip` preserves 598 independent checks. It adds 561 Probability proofs through the original Martingales driver boundary, 36 proofs from the earlier Jordan metric-spaces article, and the Bitmatch initializer exported using its quoted local witness.

Checkpoint part `native-108.zip` preserves 48 independent checks from Dirichlet, an earlier Jordan article, and the Cooper conversion initializers. It retains the original Bitmatch attempt and adds source ranges and original HOL signatures for five runtime theorem generators in Ramsey, HOL By, Frag, and Word Automata.

Checkpoint part `native-107.zip` preserves 62 independently checked proofs. It includes all 39 Constructible proofs from the run that compiled the checker before the article bound `length`, and 23 more Dirichlet proofs from the original prerequisites. It also retains the original signatures and source ranges for three record theorem generators.

Checkpoint part `native-106.zip` preserves 130 independent checks. It adds the last 33 Fifteen Theorem checks, all 48 newly exported Words proofs, 47 Apéry prefix checks, and the first two Dirichlet checks. The part retains the first Constructible checker-startup failure, the Dirichlet exporter interruption, and the original runtime signatures for the five remaining Words theorem generators.

Checkpoint part `native-105.zip` preserves 361 independent Jordan checks, 38 more Fifteen Theorem checks, and two original Apéry prefix attempt records. The Jordan archive includes the exact driver prefix and the recorded treatment of the historical refinement tactics.

Checkpoint part `native-104.zip` preserves 493 independently checked results from Transcendentals, Probability, Wilf–Zeilberger, `100/independence.ml`, Pratt, and the Complex and Rqe quantifier-elimination developments. It also includes the original runtime signatures and exact source ranges for both theorem-generating calls in `Mizarlight/miz2a.ml`.

Checkpoint part `native-103.zip` preserves 375 independently checked proofs. The new batches include Transcendentals, Fifteen Theorem, and three local proofs exported automatically from Bernoulli, Pocklington, and Matroids. The three local proofs carry exact producer receipts for the proof provenance reports.

Checkpoint part `native-102.zip` preserves 625 independently checked proofs. It includes the Derivatives and Canal batches, the named-premise repairs in `realarith.ml`, and the last eager pi-series lemma. It also retains eight verified runtime proof-generator records and the repeat failure for `COLLINEAR_KLEINIFY_MOEBIUS`.

Checkpoint part `native-101.zip` preserves 448 independently checked proofs. The new batches include 138 Fifteen Theorem, 74 Gamma, and 78 Probability measure proofs. The checkpoint also records the bootstrap recursion repair, the compact Model and Logic proof texts, and the independent NIST curve proof checks.

Checkpoint part `native-100.zip` preserves 94 more independently checked Fifteen Theorem proofs, both eager Boyer–Moore reset lemmas, and 51 proofs from the original Cauchy-dependent Misiurewicz and independence loaders. It also retains 15 loader-backed signatures and source ranges for runtime proof generators in the quantifier-elimination and Boyer–Moore developments.

Checkpoint part `native-099.zip` preserves the independently checked proof of `EXTREME_POINT_OF_CONIC_HULL` and 2 Cauchy proof recoveries, including `SIMPLE_CLOSED_PATH_WINDING_NUMBER_INSIDE`. It also preserves 46 more independently checked Fifteen Theorem proofs.

Checkpoint part `native-098.zip` preserves 140 independently checked Moretop proofs and the last 49 independently checked Degree proofs from the complete 388-binding pass. It also preserves the eager choice lemma from `Examples/mizar.ml`, the declarative power-of-a-point proof in `100/chords.ml`, 24 Topology and 12 group and ring proof rechecks with fewer type annotations, and the original standalone Canal loader failure at `MEASURABLE_ON_CONST`.

Checkpoint part `native-097.zip` preserves the last 2 independently checked proofs from the first complete Cauchy pass and 44 more independently checked Fifteen Theorem proofs. The Cauchy pass records outcomes for all 484 original bindings and 465 independently checked proofs.

Checkpoint part `native-096.zip` preserves 47 more independently checked Degree proofs. It also records the original source ranges, loader signatures, and reproduction commands for three proof generators in `Library/records.ml`.

Checkpoint part `native-095.zip` preserves 47 more independently checked Cauchy proofs and 48 more independently checked Degree proofs with their original HOL sequents.

Checkpoint part `native-094.zip` preserves a fresh independent check of `SIMPLICIAL_SUBDIVISION_OF_CELL_COMPLEX_LOWDIM` against its exact original sequent. It also preserves 46 newly checked Degree proofs.

Checkpoint part `native-093.zip` preserves 141 more independently checked Degree proofs and 48 more independently checked Fifteen Theorem proofs with their original HOL sequents.

Checkpoint part `native-092.zip` preserves 44 independently checked Degree proofs, 46 additional Cauchy proofs, and 48 additional Fifteen Theorem proofs. The Degree batch used the original prerequisites from the rebuilt DMTCP stage.

Checkpoint part `native-091.zip` adds 294 independently checked Jordan proofs, 47 Cauchy proofs, and 46 Fifteen Theorem proofs. It also retains the checked declarative proof of `POLYTOPE_LINEAR_IMAGE_EQ`. The Jordan archive includes the full original binding inventory and results for the remaining proof attempts.

Checkpoint part `native-090.zip` preserves six independently checked Jordan proofs, two measure proofs that complete the eight-proof recovery batch, and 46 more checked Fifteen Theorem proofs. The Jordan retry retains the original driver prefix and records the two preloaded refinement references it snapshots at each binding.

Checkpoint part `native-089.zip` preserves the declarative proof of `EXPOSED_FACE_OF_LINEAR_IMAGE` and 48 additional Cauchy proofs. The independent HOL readers matched the original sequents.

Checkpoint part `native-088.zip` preserves the complete set of 347 independently checked polytope proofs from the original profile and a separate declarative proof of `FACE_OF_LINEAR_IMAGE`. It also adds 91 independently checked Cauchy proofs and two measure proofs.

Checkpoint part `native-087.zip` preserves 285 independently checked polytope proofs from the active reader and the first 98 additional Fifteen Theorem proofs from the complete original file. Both sets retain their original sequents.

Checkpoint part `native-086.zip` preserves 94 additional Cauchy proofs and 3 additional measure proofs independently checked in their original contexts.

Checkpoint part `native-085.zip` preserves three additional homology proofs whose repaired Miz3 text matched the original sequents. The same part records the pinned `Cadical/make.ml` loading all four original support files and returning with an empty source binding inventory.

Checkpoint parts `native-083.zip` and `native-084.zip` preserve the first 90 independently checked Cauchy proofs and their original sequents. Part `native-084.zip` also retains the first three of twelve measure retries from their saved original context, including one newly checked proof. The rewritten files still need their whole-file checks.

Checkpoint part `native-070.zip` preserves 165 independently checked elliptic-curve proofs from the structural `EC/make.ml` prefix. Twelve complete source files account for 163 of those proofs. The original structural driver reached the other two in the prefix of `EC/computegroup.ml`.

Checkpoint part `native-065.zip` preserves 68 independently checked proofs from the first `Tutorial/all.ml` session, one previously checked core prerequisite, and 92 additional measure proofs. It also retains the original load transcript for the later Tutorial notation conflict. The checkpoint manifest records the archive size and SHA-256.

The latest source edition embeds 47,966 independently checked proofs across 463 original files and has 459 complete-file receipts. It ships the importer and native regression transcript identified in the release manifest. [Download the 47,966-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47966-exporter-evidence).

The prior source edition embeds 47,966 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 16 proofs. The original loading contexts returned the rewritten files after checking 979 embedded sequents in `Autoformalization/fifteen_theorem.ml`. [Download the 47,966-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47966).

The prior source edition embeds 47,950 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 2 proofs. The original loading contexts returned the rewritten files after checking 15 embedded sequents in `EC/nistp521.ml`. [Download the 47,950-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47950).

The prior source edition embeds 47,948 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 2 proofs. The original loading contexts returned the rewritten files after checking 15 embedded sequents in `EC/nistp384.ml`. [Download the 47,948-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47948).

The prior source edition embeds 47,946 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 3 proofs. The original loading contexts returned the rewritten files after checking 202 embedded sequents in `Multivariate/derivatives.ml`, 769 embedded sequents in `Multivariate/measure.ml`, 78 embedded sequents in `IEEE/float_thms.hl`, 893 embedded sequents in `Multivariate/integration.ml`. [Download the 47,946-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47946).

The prior source edition embeds 47,943 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 1 proofs. The original loading contexts returned the rewritten files after checking 9 embedded sequents in `EC/xzprojective.ml`. [Download the 47,943-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47943).

The prior source edition embeds 47,942 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 2 proofs. The original loading contexts returned the rewritten files after checking 145 embedded sequents in `Multivariate/moretop.ml`, 72 embedded sequents in `100/platonic.ml`. [Download the 47,942-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47942).

The prior source edition embeds 47,940 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 3 proofs. The original loading contexts returned the rewritten files after checking 892 embedded sequents in `Multivariate/integration.ml`, 768 embedded sequents in `Multivariate/measure.ml`, 46 embedded sequents in `100/pascal.ml`, 84 embedded sequents in `IEEE/fixed_thms.hl`, 4 embedded sequents in `Examples/sylvester_gallai.ml`. [Download the 47,940-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47940).

The prior source edition embeds 47,937 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 3 proofs. The original loading contexts returned the rewritten files after checking 1,354 embedded sequents in `Multivariate/realanalysis.ml`, 2 embedded sequents in `Examples/borsuk.ml`, 7 embedded sequents in `Examples/division_algebras.ml`. [Download the 47,937-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47937).

The prior source edition embeds 47,934 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 2 proofs. The original loading contexts returned the rewritten files after checking 68 embedded sequents in `Formal_ineqs/arith/arith_num.hl`. [Download the 47,934-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47934).

The prior source edition embeds 47,932 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 39 embedded sequents in `Library/frag.ml`, 53 embedded sequents in `Examples/prog.ml`, 51 embedded sequents in `Examples/doomsday.ml`, 78 embedded sequents in `IEEE/float_thms.hl`. [Download the 47,932-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47932-ieee-typing-and-shared-core-origins).

The prior source edition embeds 47,932 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 2 proofs. The original loading contexts returned the rewritten files after checking 17 embedded sequents in `Functionspaces/L2.ml`. [Download the 47,932-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47932).

The prior source edition embeds 47,930 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 1 proofs. The original loading contexts returned the rewritten files after checking 36 embedded sequents in `Multivariate/paracompact.ml`. [Download the 47,930-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47930).

The prior source edition embeds 47,929 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 1 proofs. The original loading contexts returned the rewritten files after checking 41 embedded sequents in `100/independence.ml`. [Download the 47,929-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47929).

The prior source edition embeds 47,928 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 1 proofs. The original loading contexts returned the rewritten files after checking 22 embedded sequents in `100/descartes.ml`. [Download the 47,928-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47928).

The prior source edition embeds 47,927 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 10 proofs. The original loading contexts returned the rewritten files after checking 3 embedded sequents in `thecops.ml`, 14 embedded sequents in `EC/edwards25519.ml`, 17 embedded sequents in `EC/montgomery.ml`, 2,450 embedded sequents in `Multivariate/topology.ml`, 9 embedded sequents in `100/birthday.ml`, 8 embedded sequents in `100/konigsberg.ml`. [Download the 47,927-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47927).

The prior source edition embeds 47,917 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 3 proofs. The original loading contexts returned the rewritten files after checking 928 embedded sequents in `Multivariate/convex.ml`. [Download the 47,917-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47917).

The prior source edition embeds 47,914 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 3 proofs. The original loading contexts returned the rewritten files after checking 66 embedded sequents in `Formal_ineqs/arith/arith_num.hl`. [Download the 47,914-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47914).

The prior source edition embeds 47,911 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 0 proofs. Original fresh HOL sessions returned the rewritten ranges with 1 sequents matched in `miz3/Samples/wishes.ml`. [Download the 47,911-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47911-wishes-original-prefix-and-proof-hole).

The prior source edition embeds 47,911 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 1 proofs. The original loading contexts returned the rewritten files after checking 159 embedded sequents in `100/fourier.ml`. [Download the 47,911-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47911).

The prior source edition embeds 47,910 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 11 proofs. The original loading contexts returned the rewritten files after checking 16 embedded sequents in `EC/curve25519.ml`. [Download the 47,910-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47910).

The prior source edition embeds 47,899 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 87 embedded sequents in `100/bertrand.ml`. [Download the 47,899-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47899-100-bertrand-original-prerequisites-fresh-automatic-origins-with-pari).

The prior source edition embeds 47,899 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 1 proofs. The original loading contexts returned the rewritten files after checking 71 embedded sequents in `100/platonic.ml`. [Download the 47,899-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47899).

The prior source edition embeds 47,898 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 96 embedded sequents in `100/ramsey.ml`. [Download the 47,898-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47898-100-ramsey-original-prerequisites-fresh-automatic-origins).

The prior source edition embeds 47,898 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 8 proofs. The original loading contexts returned the rewritten files after checking 30 embedded sequents in `Formal_ineqs/arith/more_float.hl`. [Download the 47,898-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47898).

The prior source edition embeds 47,890 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 1 proofs. The original loading contexts returned the rewritten files after checking 113 embedded sequents in `100/green.ml`. [Download the 47,890-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47890).

The prior source edition embeds 47,889 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 3 proofs. The original loading contexts returned the rewritten files after checking 227 embedded sequents in `Geometric_Algebra/geometricalgebra.ml`. [Download the 47,889-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47889).

The prior source edition embeds 47,886 independently checked proofs across 463 original files and has 459 complete-file receipts. It ships the importer and native regression transcript identified in the release manifest. [Download the 47,886-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47886-exporter-evidence).

The prior source edition embeds 47,886 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 2 proofs. The original loading contexts returned the rewritten files after checking 963 embedded sequents in `Autoformalization/fifteen_theorem.ml`. [Download the 47,886-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47886).

The prior source edition embeds 47,884 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 1 proofs. The original loading contexts returned the rewritten files after checking 45 embedded sequents in `100/pascal.ml`. [Download the 47,884-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47884).

The prior source edition embeds 47,883 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 2 proofs. The original loading contexts returned the rewritten files after checking 76 embedded sequents in `Formal_ineqs/taylor/m_taylor_arith.hl`. [Download the 47,883-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47883).

The prior source edition embeds 47,881 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 4 proofs. The original loading contexts returned the rewritten files after checking 412 embedded sequents in `Functionspaces/cfunspace.ml`. [Download the 47,881-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47881).

The prior source edition embeds 47,877 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 43 proofs. The original loading contexts returned the rewritten files after checking 74 embedded sequents in `Formal_ineqs/taylor/m_taylor_arith.hl`. [Download the 47,877-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47877).

The prior source edition embeds 47,834 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 32 proofs. The original loading contexts returned the rewritten files after checking 96 embedded sequents in `Multivariate/clifford.ml`. [Download the 47,834-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47834).

The prior source edition embeds 47,802 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 98 proofs. The original loading contexts returned the rewritten files after checking 408 embedded sequents in `Functionspaces/cfunspace.ml`. [Download the 47,802-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47802).

The prior source edition embeds 47,704 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 33 embedded sequents in `Model/syntax.ml`, 64 embedded sequents in `Model/modelset.ml`, 30 embedded sequents in `Model/semantics.ml`. [Download the 47,704-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47704-model-exact-original-driver-automatic-origins).

The prior source edition embeds 47,704 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 6 proofs. The original loading contexts returned the rewritten files after checking 39 embedded sequents in `Formal_ineqs/verifier/m_verifier.hl`. [Download the 47,704-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47704).

The prior source edition embeds 47,698 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 4 proofs. The original loading contexts returned the rewritten files after checking 224 embedded sequents in `Geometric_Algebra/geometricalgebra.ml`. [Download the 47,698-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47698).

The prior source edition embeds 47,694 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 6 proofs. The original loading contexts returned the rewritten files after checking 16 embedded sequents in `Formal_ineqs/trig/exp_log.hl`. [Download the 47,694-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47694).

The prior source edition embeds 47,688 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 2,464 embedded sequents in `Multivariate/metric.ml`. [Download the 47,688-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47688-metric-ranked-archived-compaction).

The prior source edition embeds 47,688 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 12 proofs. The original loading contexts returned the rewritten files after checking 33 embedded sequents in `Formal_ineqs/verifier/m_verifier.hl`. [Download the 47,688-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47688).

The prior source edition embeds 47,676 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 2 proofs. The original loading contexts returned the rewritten files after checking 2,450 embedded sequents in `Multivariate/topology.ml`. [Download the 47,676-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47676).

The prior source edition embeds 47,674 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 1 proofs. The original loading contexts returned the rewritten files after checking 89 embedded sequents in `Autoformalization/three_squares.ml`. [Download the 47,674-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47674).

The prior source edition embeds 47,673 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 5 proofs. The original loading contexts returned the rewritten files after checking 18 embedded sequents in `Examples/misiurewicz.ml`. [Download the 47,673-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47673).

The prior source edition embeds 47,668 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 767 embedded sequents in `Multivariate/measure.ml`. [Download the 47,668-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47668-measure-ranked-archived-compaction).

The prior source edition embeds 47,668 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 97 embedded sequents in `Jordan/float.ml`. [Download the 47,668-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47668-jordan-float-original-automatic-origins-from-core).

The prior source edition embeds 47,668 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 6 proofs. The original loading contexts returned the rewritten files after checking 1,064 embedded sequents in `Multivariate/paths.ml`. [Download the 47,668-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47668).

The prior source edition embeds 47,662 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 104 embedded sequents in `Multivariate/geom.ml`, 59 embedded sequents in `Multivariate/lpspaces.ml`. [Download the 47,662-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47662-realanalysis-descendants-exact-automatic-origins-qualified-loader).

The prior source edition embeds 47,662 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 1,207 embedded sequents in `Library/grouptheory.ml`, 2,062 embedded sequents in `Library/ringtheory.ml`. [Download the 47,662-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47662-algebra-ranked-archived-compaction).

The prior source edition embeds 47,662 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 4 proofs. The original loading contexts returned the rewritten files after checking 480 embedded sequents in `Multivariate/cauchy.ml`. [Download the 47,662-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47662).

The prior source edition embeds 47,658 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 22 embedded sequents in `EC/edwards.ml`. [Download the 47,658-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47658-ec-edwards-compact-archived-proof).

The prior source edition embeds 47,658 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 2,448 embedded sequents in `Multivariate/topology.ml`. [Download the 47,658-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47658-topology-ranked-archived-compaction).

The prior source edition embeds 47,658 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 5 proofs. The original loading contexts returned the rewritten files after checking 12 embedded sequents in `100/isoperimetric.ml`. [Download the 47,658-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47658).

The prior source edition embeds 47,653 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 1 proofs. The original loading contexts returned the rewritten files after checking 44 embedded sequents in `100/pick.ml`. [Download the 47,653-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47653).

The prior source edition embeds 47,652 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 4 proofs. The original loading contexts returned the rewritten files after checking 925 embedded sequents in `Multivariate/convex.ml`. [Download the 47,652-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47652).

The prior source edition embeds 47,648 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 2 proofs. The original loading contexts returned the rewritten files after checking 112 embedded sequents in `100/green.ml`. [Download the 47,648-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47648).

The prior source edition embeds 47,646 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 37 embedded sequents in `100/four_squares.ml`. [Download the 47,646-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47646-100-four-squares-original-prerequisites-all-original-unclassified-origins).

The prior source edition embeds 47,646 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 4 proofs. The original loading contexts returned the rewritten files after checking 100 embedded sequents in `Multivariate/gamma.ml`, 89 embedded sequents in `100/pnt.ml`. [Download the 47,646-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47646).

The prior source edition embeds 47,642 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 85 embedded sequents in `100/piseries.ml`. [Download the 47,642-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47642-100-piseries-original-prerequisites-all-original-unclassified-origins).

The prior source edition embeds 47,642 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 2 proofs. The original loading contexts returned the rewritten files after checking 87 embedded sequents in `100/pnt.ml`. [Download the 47,642-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47642).

The prior source edition embeds 47,640 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 1 proofs. The original loading contexts returned the rewritten files after checking 22 embedded sequents in `EC/edwards.ml`. [Download the 47,640-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47640).

The prior source edition embeds 47,639 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 16 proofs. The original loading contexts returned the rewritten files after checking 98 embedded sequents in `Multivariate/gamma.ml`, 43 embedded sequents in `100/pick.ml`, 85 embedded sequents in `100/pnt.ml`. [Download the 47,639-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47639).

The prior source edition embeds 47,623 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 3 proofs. The original loading contexts returned the rewritten files after checking 70 embedded sequents in `100/dirichlet.ml`. [Download the 47,623-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47623).

The prior source edition embeds 47,620 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 41 embedded sequents in `100/pick.ml`. [Download the 47,620-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47620-100-pick-original-prerequisites-original-structured-typing).

The prior source edition embeds 47,620 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 85 embedded sequents in `100/piseries.ml`. [Download the 47,620-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47620-100-piseries-original-prerequisites-original-structured-typing).

The prior source edition embeds 47,620 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds the original Rqe example loader attempts and a reproduction route to the file ledger. [Download the 47,620-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47620-original-load-evidence).

The prior source edition embeds 47,620 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 5 proofs. The original loading contexts returned the rewritten files after checking 293 embedded sequents in `Multivariate/flyspeck.ml`. [Download the 47,620-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47620).

The prior source edition embeds 47,615 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 40 embedded sequents in `Logic/birkhoff.ml`, 28 embedded sequents in `Logic/canon.ml`, 64 embedded sequents in `Logic/fol.ml`, 16 embedded sequents in `Logic/fol_prop.ml`, 49 embedded sequents in `Logic/fole.ml`, 73 embedded sequents in `Logic/given.ml`, 45 embedded sequents in `Logic/givensem.ml`, 13 embedded sequents in `Logic/herbrand.ml`, 29 embedded sequents in `Logic/linear.ml`, 45 embedded sequents in `Logic/lpo.ml`, 53 embedded sequents in `Logic/positive.ml`, 35 embedded sequents in `Logic/prenex.ml`, 23 embedded sequents in `Logic/prolog.ml`, 38 embedded sequents in `Logic/resolution.ml`, 31 embedded sequents in `Logic/skolem.ml`, 31 embedded sequents in `Logic/support.ml`, 8 embedded sequents in `Logic/trs.ml`, 66 embedded sequents in `Logic/unif.ml`, 796 embedded sequents in `Divstep/hull_light.ml`. [Download the 47,615-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47615-logic-and-divstep-original-automatic-origins).

The prior source edition embeds 47,615 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 3 proofs. The original loading contexts returned the rewritten files after checking 288 embedded sequents in `Multivariate/flyspeck.ml`, 4 embedded sequents in `Tutorial/Custom_tactics.ml`. [Download the 47,615-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47615).

The prior source edition embeds 47,612 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 2 proofs. The original loading contexts returned the rewritten files after checking 1,353 embedded sequents in `Multivariate/realanalysis.ml`, 83 embedded sequents in `Multivariate/msum.ml`. [Download the 47,612-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47612).

The prior source edition embeds 47,610 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 1 proofs. The original loading contexts returned the rewritten files after checking 81 embedded sequents in `Examples/hol88.ml`, 312 embedded sequents in `Library/transc.ml`, 2,464 embedded sequents in `Multivariate/metric.ml`, 286 embedded sequents in `Multivariate/flyspeck.ml`. [Download the 47,610-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47610-hol88-transcendence-and-metric-automatic-origins-and-flyspeck).

The prior source edition embeds 47,609 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 767 embedded sequents in `Multivariate/measure.ml`. [Download the 47,609-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47609-measure-declarative-typing-refinements).

The prior source edition embeds 47,609 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 2,448 embedded sequents in `Multivariate/topology.ml`, 44 embedded sequents in `Arithmetic/godel.ml`, 110 embedded sequents in `Arithmetic/derived.ml`, 8 embedded sequents in `Examples/brunn_minkowski.ml`, 127 embedded sequents in `Complex/complexnumbers.ml`, 145 embedded sequents in `Rqe/work_thms.ml`, 483 embedded sequents in `Library/analysis.ml`. [Download the 47,609-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47609-structured-proof-typing-refinements).

The prior source edition embeds 47,609 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 1 proofs. The original loading contexts returned the rewritten files after checking 796 embedded sequents in `Divstep/hull_light.ml`. [Download the 47,609-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47609).

The prior source edition embeds 47,608 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 1 proofs. The original loading contexts returned the rewritten files after checking 41 embedded sequents in `100/pick.ml`, 483 embedded sequents in `Library/analysis.ml`. [Download the 47,608-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47608).

The prior source edition embeds 47,607 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 2 proofs. The original loading contexts returned the rewritten files after checking 285 embedded sequents in `Multivariate/flyspeck.ml`, 117 embedded sequents in `Examples/cooper.ml`. [Download the 47,607-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47607).

The prior source edition embeds 47,605 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 9 proofs. The original loading contexts returned the rewritten files after checking 892 embedded sequents in `Multivariate/integration.ml`, 54 embedded sequents in `Arithmetic/arithprov.ml`. [Download the 47,605-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47605).

The prior source edition embeds 47,596 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 119 embedded sequents in `Library/rstc.ml`, 96 embedded sequents in `Library/isum.ml`. [Download the 47,596-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47596-rstc-and-isum-exporter-provenance).

The prior source edition embeds 47,596 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 1,058 embedded sequents in `Multivariate/paths.ml`. [Download the 47,596-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47596-multivariate-paths-original-prerequisites-original-largest-typing).

The prior source edition embeds 47,596 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 4 proofs. The original loading contexts returned the rewritten files after checking 501 embedded sequents in `int.ml`, 110 embedded sequents in `100/green.ml`, 158 embedded sequents in `100/fourier.ml`. [Download the 47,596-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47596).

The prior source edition embeds 47,592 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 3 proofs. The original loading contexts returned the rewritten files after checking 500 embedded sequents in `int.ml`. [Download the 47,592-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47592).

The prior source edition embeds 47,589 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 52 embedded sequents in `Arithmetic/sigmacomplete.ml`. [Download the 47,589-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47589-original-sigmacomplete-typing).

The prior source edition embeds 47,589 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 14 proofs. The original loading contexts returned the rewritten files after checking 2,448 embedded sequents in `Multivariate/topology.ml`, 921 embedded sequents in `Multivariate/convex.ml`, 144 embedded sequents in `Multivariate/moretop.ml`, 13 embedded sequents in `Examples/misiurewicz.ml`. [Download the 47,589-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47589).

The prior source edition embeds 47,575 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 11 proofs. The original loading contexts returned the rewritten files after checking 767 embedded sequents in `Multivariate/measure.ml`. [Download the 47,575-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47575).

The prior source edition embeds 47,564 independently checked proofs across 463 original files and has 459 complete-file receipts. It ships the importer and native regression transcript identified in the release manifest. [Download the 47,564-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47564-exporter-evidence).

The prior source edition embeds 47,564 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 3 proofs. The original loading contexts returned the rewritten files after checking 77 embedded sequents in `100/pnt.ml`. [Download the 47,564-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47564).

The prior source edition embeds 47,561 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 1 proofs. The original loading contexts returned the rewritten files after checking 16 embedded sequents in `EC/montgomery.ml`, 294 embedded sequents in `Formal_ineqs/lib/ssrnat.hl`. [Download the 47,561-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47561).

The prior source edition embeds 47,560 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 130 embedded sequents in `GL/k4lr.ml`, 113 embedded sequents in `Formal_ineqs/lib/ssrbool.hl`, 756 embedded sequents in `Multivariate/measure.ml`. [Download the 47,560-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47560-gl-ssrbool-and-measure-original-refinements).

The prior source edition embeds 47,560 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 1 proofs. The original loading contexts returned the rewritten files after checking 21 embedded sequents in `EC/edwards.ml`. [Download the 47,560-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47560).

The prior source edition embeds 47,559 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 6 proofs. The original loading contexts returned the rewritten files after checking 381 embedded sequents in `Multivariate/degree.ml`. [Download the 47,559-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47559).

The prior source edition embeds 47,553 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 1 proofs. The original loading contexts returned the rewritten files after checking 220 embedded sequents in `Geometric_Algebra/geometricalgebra.ml`. [Download the 47,553-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47553).

The prior source edition embeds 47,552 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 5 proofs. The original loading contexts returned the rewritten files after checking 86 embedded sequents in `Jordan/misc_defs_and_lemmas.ml`, 219 embedded sequents in `Geometric_Algebra/geometricalgebra.ml`. [Download the 47,552-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47552).

The prior source edition embeds 47,547 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 6 proofs. The original loading contexts returned the rewritten files after checking 213 embedded sequents in `Jordan/metric_spaces.ml`. [Download the 47,547-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47547).

The prior source edition embeds 47,541 independently checked proofs across 463 original files and has 459 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 44 embedded sequents in `class.ml`. [Download the 47,541-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47541-class-original-checked-compact-tactics).

The prior source edition embeds 47,541 independently checked proofs across 463 original files and has 458 complete-file receipts. It adds 6 proofs. The original loading contexts returned the rewritten files after checking 2 embedded sequents in `Formal_ineqs/trig/atn_eval.hl`, 2 embedded sequents in `Formal_ineqs/trig/cos_bounds_eval.hl`, 51 embedded sequents in `Formal_ineqs/trig/cos_eval.hl`. [Download the 47,541-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47541).

The prior source edition embeds 47,535 independently checked proofs across 461 original files and has 456 complete-file receipts. It adds 42 proofs. The original loading contexts returned the rewritten files after checking 42 embedded sequents in `WZ/examples.ml`. [Download the 47,535-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47535).

The prior source edition embeds 47,493 independently checked proofs across 460 original files and has 455 complete-file receipts. It adds 2 proofs. The original loading contexts returned the rewritten files after checking 1 embedded sequents in `bool.ml`, 13 embedded sequents in `trivia.ml`, 3 embedded sequents in `thecops.ml`, 2 embedded sequents in `quot.ml`, 12 embedded sequents in `nums.ml`, 1 embedded sequents in `ind_defs.ml`, 1 embedded sequents in `Rqe/examples.ml`, 63 embedded sequents in `Formal_ineqs/arith/arith_num.hl`. [Download the 47,493-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47493).

The prior source edition embeds 47,491 independently checked proofs across 459 original files and has 449 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 44 embedded sequents in `100/pascal.ml`. [Download the 47,491-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47491-100-pascal-original-prerequisites-original-ranked-pascal-typing).

The prior source edition embeds 47,491 independently checked proofs across 459 original files and has 449 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 140 embedded sequents in `GL/gl.ml`, 156 embedded sequents in `Library/matroids.ml`. [Download the 47,491-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47491-gl-and-matroids-original-automation).

The prior source edition embeds 47,491 independently checked proofs across 459 original files and has 449 complete-file receipts. It adds 3 proofs. The original loading contexts returned the rewritten files after checking 79 embedded sequents in `Jordan/real_ext.ml`, 22 embedded sequents in `Formal_ineqs/arith/more_float.hl`. [Download the 47,491-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47491).

The prior source edition embeds 47,488 independently checked proofs across 459 original files and has 449 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 145 embedded sequents in `Rqe/work_thms.ml`. [Download the 47,488-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47488-rqe-original-automation-and-miz3-generator).

The prior source edition embeds 47,488 independently checked proofs across 459 original files and has 449 complete-file receipts. It adds 2 proofs. The original loading contexts returned the rewritten files after checking 10 embedded sequents in `Permutation/qsort.ml`, 180 embedded sequents in `Multivariate/misc.ml`, 183 embedded sequents in `Unity/mk_leadsto.ml`, 35 embedded sequents in `pair.ml`. [Download the 47,488-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47488).

The prior source edition embeds 47,486 independently checked proofs across 459 original files and has 448 complete-file receipts. It adds 2 proofs. The original loading contexts returned the rewritten files after checking 2,464 embedded sequents in `Multivariate/metric.ml`. [Download the 47,486-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47486).

The prior source edition embeds 47,484 independently checked proofs across 459 original files and has 448 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 217 embedded sequents in `Geometric_Algebra/geometricalgebra.ml`. [Download the 47,484-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47484).

The prior source edition embeds 47,484 independently checked proofs across 459 original files and has 448 complete-file receipts. It adds 4 proofs. The original loading contexts returned the rewritten files after checking 2,447 embedded sequents in `Multivariate/topology.ml`, 201 embedded sequents in `Library/pocklington.ml`, 22 embedded sequents in `Tutorial/Defining_new_types.ml`, 217 embedded sequents in `Geometric_Algebra/geometricalgebra.ml`. [Download the 47,484-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47484-original-lexical-and-automatic-replays).

The prior source edition embeds 47,480 independently checked proofs across 459 original files and has 448 complete-file receipts. It adds 3 proofs. The original loading contexts returned the rewritten files after checking 64 embedded sequents in `Model/modelset.ml`, 321 embedded sequents in `Multivariate/determinants.ml`, 29 embedded sequents in `Permutation/morelist.ml`, 47 embedded sequents in `Examples/holby.ml`. [Download the 47,480-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47480-bootstrap-generators-and-fixed-original-replays).

The prior source edition embeds 47,477 independently checked proofs across 459 original files and has 448 complete-file receipts. It adds 22 proofs. The original loading contexts returned the rewritten files after checking 885 embedded sequents in `Multivariate/integration.ml`. [Download the 47,477-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47477).

The prior source edition embeds 47,455 independently checked proofs across 459 original files and has 448 complete-file receipts. It adds 2 proofs. The original loading contexts returned the rewritten files after checking 321 embedded sequents in `Multivariate/determinants.ml`. [Download the 47,455-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47455).

The prior source edition embeds 47,453 independently checked proofs across 459 original files and has 448 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 35 embedded sequents in `Multivariate/paracompact.ml`. [Download the 47,453-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47453-multivariate-paracompact-original-prerequisites-ranked-typing-warm-ordinary-driver).

The prior source edition embeds 47,453 independently checked proofs across 459 original files and has 448 complete-file receipts. It adds 2 proofs. The original loading contexts returned the rewritten files after checking 64 embedded sequents in `Formal_ineqs/trig/series.hl`. [Download the 47,453-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47453).

The prior source edition embeds 47,451 independently checked proofs across 459 original files and has 448 complete-file receipts. It adds 8 proofs. The original loading contexts returned the rewritten files after checking 251 embedded sequents in `arith.ml`, 28 embedded sequents in `calc_num.ml`, 32 embedded sequents in `calc_rat.ml`, 15 embedded sequents in `Functionspaces/L2.ml`, 497 embedded sequents in `int.ml`, 145 embedded sequents in `Rqe/work_thms.ml`. [Download the 47,451-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47451).

The prior source edition embeds 47,443 independently checked proofs across 459 original files and has 448 complete-file receipts. It adds 1 proofs. The original loading contexts returned the rewritten files after checking 175 embedded sequents in `100/e_is_transcendental.ml`, 310 embedded sequents in `Functionspaces/cfunspace.ml`. [Download the 47,443-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47443).

The prior source edition embeds 47,442 independently checked proofs across 459 original files and has 448 complete-file receipts. It adds 10 proofs. The original loading contexts returned the rewritten files after checking 795 embedded sequents in `Divstep/hull_light.ml`. [Download the 47,442-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47442).

The prior source edition embeds 47,432 independently checked proofs across 459 original files and has 448 complete-file receipts. It adds 1 proofs. The original loading contexts returned the rewritten files after checking 22 embedded sequents in `100/cubedissection.ml`. [Download the 47,432-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47432).

The prior source edition embeds 47,431 independently checked proofs across 459 original files and has 448 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 175 embedded sequents in `100/e_is_transcendental.ml`. [Download the 47,431-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47431-100-e-is-transcendental-original-prerequisites-before-source-unknown-provenance).

The prior source edition embeds 47,431 independently checked proofs across 459 original files and has 448 complete-file receipts. It adds 1 proofs. The original loading contexts returned the rewritten files after checking 20 embedded sequents in `GL/modal.ml`. [Download the 47,431-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47431).

The prior source edition embeds 47,430 independently checked proofs across 459 original files and has 448 complete-file receipts. It adds 24 proofs. The original loading contexts returned the rewritten files after checking 249 embedded sequents in `arith.ml`, 29 embedded sequents in `wf.ml`, 26 embedded sequents in `calc_num.ml`, 2 embedded sequents in `normalizer.ml`, 4 embedded sequents in `grobner.ml`, 104 embedded sequents in `Multivariate/geom.ml`, 127 embedded sequents in `Complex/complexnumbers.ml`, 310 embedded sequents in `Multivariate/complexes.ml`, 193 embedded sequents in `Quaternions/quaternion.hl`, 104 embedded sequents in `Examples/apery.ml`, 70 embedded sequents in `100/platonic.ml`. [Download the 47,430-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47430).

The prior source edition embeds 47,406 independently checked proofs across 459 original files and has 447 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 249 embedded sequents in `arith.ml`, 29 embedded sequents in `wf.ml`, 26 embedded sequents in `calc_num.ml`, 2 embedded sequents in `normalizer.ml`, 4 embedded sequents in `grobner.ml`. [Download the 47,406-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47406-core-arith-through-grobner-original-bootstrap).

The prior source edition embeds 47,406 independently checked proofs across 459 original files and has 442 complete-file receipts. It adds 23 proofs. The original loading contexts returned the rewritten files after checking 1,058 embedded sequents in `Multivariate/paths.ml`, 7 embedded sequents in `canon.ml`. [Download the 47,406-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47406).

The prior source edition embeds 47,383 independently checked proofs across 459 original files and has 441 complete-file receipts. It adds 18 proofs. Original fresh HOL sessions returned the rewritten ranges with 104 sequents matched in `Examples/apery.ml`. [Download the 47,383-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47383).

The prior source edition embeds 47,365 independently checked proofs across 459 original files and has 441 complete-file receipts. It adds 9 proofs. The original loading contexts returned the rewritten files after checking 476 embedded sequents in `Multivariate/cauchy.ml`. [Download the 47,365-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47365).

The prior source edition embeds 47,356 independently checked proofs across 459 original files and has 441 complete-file receipts. It adds 1 proofs. Original fresh HOL sessions returned the rewritten ranges with 86 sequents matched in `Examples/apery.ml`. [Download the 47,356-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47356).

The prior source edition embeds 47,355 independently checked proofs across 459 original files and has 441 complete-file receipts. It adds 38 proofs. Original fresh HOL sessions returned the rewritten ranges with 85 sequents matched in `Examples/apery.ml`. [Download the 47,355-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47355).

The prior source edition embeds 47,317 independently checked proofs across 459 original files and has 441 complete-file receipts. It adds 3 proofs. The original loading contexts returned the rewritten files after checking 1,166 embedded sequents in `Multivariate/vectors.ml`, 71 embedded sequents in `WZ/wz.ml`. [Download the 47,317-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47317).

The prior source edition embeds 47,314 independently checked proofs across 459 original files and has 441 complete-file receipts. It adds 4 proofs. The original loading contexts returned the rewritten files after checking 36 embedded sequents in `Examples/machin.ml`. [Download the 47,314-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47314).

The prior source edition embeds 47,310 independently checked proofs across 459 original files and has 441 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 218 embedded sequents in `Library/integer.ml`, 150 embedded sequents in `Library/products.ml`, 140 embedded sequents in `Library/permutations.ml`, 146 embedded sequents in `Library/wo.ml`. [Download the 47,310-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47310-library-closed-original-sequents).

The prior source edition embeds 47,310 independently checked proofs across 459 original files and has 441 complete-file receipts. It adds 8 proofs. The original loading contexts returned the rewritten files after checking 92 embedded sequents in `Multivariate/gamma.ml`. [Download the 47,310-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47310).

The prior source edition embeds 47,302 independently checked proofs across 459 original files and has 441 complete-file receipts. It adds 21 proofs. The original loading contexts returned the rewritten files after checking 21 embedded sequents in `100/cubedissection.ml`. [Download the 47,302-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47302).

The prior source edition embeds 47,281 independently checked proofs across 458 original files and has 440 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 150 embedded sequents in `Library/products.ml`. [Download the 47,281-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47281-library-products-original-prerequisites-unknown-provenance-replay).

The prior source edition embeds 47,281 independently checked proofs across 458 original files and has 440 complete-file receipts. It adds 29 proofs. The original loading contexts returned the rewritten files after checking 858 embedded sequents in `Library/words.ml`, 18 embedded sequents in `100/morley.ml`, 84 embedded sequents in `Multivariate/gamma.ml`, 20 embedded sequents in `Formal_ineqs/arith/float_pow.hl`, 62 embedded sequents in `Formal_ineqs/arith/arith_num.hl`. [Download the 47,281-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47281).

The prior source edition embeds 47,252 independently checked proofs across 457 original files and has 439 complete-file receipts. It adds 10 proofs. The original loading contexts returned the rewritten files after checking 1,038 embedded sequents in `Multivariate/paths.ml`. [Download the 47,252-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47252).

The prior source edition embeds 47,242 independently checked proofs across 457 original files and has 439 complete-file receipts. It adds 8 proofs. The original loading contexts returned the rewritten files after checking 37 embedded sequents in `100/four_squares.ml`, 112 embedded sequents in `lists.ml`, 52 embedded sequents in `Arithmetic/arithprov.ml`. [Download the 47,242-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47242-100-four-squares-ranked-typing).

The prior source edition embeds 47,234 independently checked proofs across 457 original files and has 439 complete-file receipts. It adds 6 proofs. The original loading contexts returned the rewritten files after checking 30 embedded sequents in `ind_types.ml`. [Download the 47,234-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47234).

The prior source edition embeds 47,228 independently checked proofs across 457 original files and has 438 complete-file receipts. It adds 10 proofs. The original loading contexts returned the rewritten files after checking 71 embedded sequents in `Examples/padics.ml`. [Download the 47,228-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47228).

The prior source edition embeds 47,218 independently checked proofs across 457 original files and has 438 complete-file receipts. It adds 11 proofs. The original loading contexts returned the rewritten files after checking 497 embedded sequents in `int.ml`, 329 embedded sequents in `Multivariate/homology.ml`, 2,445 embedded sequents in `Multivariate/topology.ml`. [Download the 47,218-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47218-topology-homology-bootstrap-and-typing-replays).

The prior source edition embeds 47,207 independently checked proofs across 457 original files and has 438 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 5 embedded sequents in `Examples/polylog.ml`, 66 embedded sequents in `Library/calc_real.ml`. [Download the 47,207-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47207-real-transcendental-original-ranked-typing).

The prior source edition embeds 47,207 independently checked proofs across 457 original files and has 438 complete-file receipts. It adds 7 proofs. The original loading contexts returned the rewritten files after checking 40 embedded sequents in `define.ml`. [Download the 47,207-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47207).

The prior source edition embeds 47,200 independently checked proofs across 457 original files and has 438 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 286 embedded sequents in `Library/card.ml`. [Download the 47,200-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47200-library-card-original-prerequisites-unknown-provenance-replay).

The prior source edition embeds 47,200 independently checked proofs across 457 original files and has 438 complete-file receipts. It adds 8 proofs. The original loading contexts returned the rewritten files after checking 2,462 embedded sequents in `Multivariate/metric.ml`. [Download the 47,200-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47200).

The prior source edition embeds 47,192 independently checked proofs across 457 original files and has 438 complete-file receipts. It adds 6 proofs. The original loading contexts returned the rewritten files after checking 32 embedded sequents in `Formal_ineqs/taylor/m_taylor.hl`. [Download the 47,192-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47192).

The prior source edition embeds 47,186 independently checked proofs across 457 original files and has 438 complete-file receipts. It adds 2 proofs. The original loading contexts returned the rewritten files after checking 26 embedded sequents in `Formal_ineqs/taylor/m_taylor.hl`. [Download the 47,186-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47186).

The prior source edition embeds 47,184 independently checked proofs across 457 original files and has 438 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 74 embedded sequents in `100/pnt.ml`. [Download the 47,184-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47184-100-pnt-original-prerequisites-ranked-typing-current-exporter).

The prior source edition embeds 47,184 independently checked proofs across 457 original files and has 438 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 78 embedded sequents in `Multivariate/gamma.ml`. [Download the 47,184-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47184-multivariate-gamma-original-prerequisites-ranked-typing-current-exporter).

The prior source edition embeds 47,184 independently checked proofs across 457 original files and has 438 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 2,443 embedded sequents in `Multivariate/topology.ml`. [Download the 47,184-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47184-topology-ranked-typing-current-direct).

The prior source edition embeds 47,184 independently checked proofs across 457 original files and has 438 complete-file receipts. It adds 23 proofs. The original loading contexts returned the rewritten files after checking 24 embedded sequents in `Formal_ineqs/taylor/m_taylor.hl`. [Download the 47,184-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47184).

The prior source edition embeds 47,161 independently checked proofs across 457 original files and has 438 complete-file receipts. It adds 15 proofs. The original loading contexts returned the rewritten files after checking 78 embedded sequents in `Multivariate/gamma.ml`, 74 embedded sequents in `100/pnt.ml`, 9 embedded sequents in `Quaternions/qcalc.hl`. [Download the 47,161-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47161).

The prior source edition embeds 47,146 independently checked proofs across 457 original files and has 438 complete-file receipts. It adds 3 proofs. Original fresh HOL sessions returned the rewritten ranges with 47 sequents matched in `Examples/apery.ml`. [Download the 47,146-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47146).

The prior source edition embeds 47,143 independently checked proofs across 457 original files and has 438 complete-file receipts. It adds 88 proofs. The original loading contexts returned the rewritten files after checking 88 embedded sequents in `Autoformalization/three_squares.ml`. [Download the 47,143-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47143).

The prior source edition embeds 47,055 independently checked proofs across 456 original files and has 437 complete-file receipts. It adds 1 proofs. The original loading contexts returned the rewritten files after checking 193 embedded sequents in `Probability/distributions.ml`. [Download the 47,055-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47055).

The prior source edition embeds 47,054 independently checked proofs across 456 original files and has 437 complete-file receipts. It adds 975 proofs. The original loading contexts returned the rewritten files after checking 961 embedded sequents in `Autoformalization/fifteen_theorem.ml`, 339 embedded sequents in `Probability/martingale_convergence.ml`, 15 embedded sequents in `Quaternions/qnormalizer.hl`, 180 embedded sequents in `Multivariate/misc.ml`. [Download the 47,054-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47054).

The prior source edition embeds 46,079 independently checked proofs across 455 original files and has 436 complete-file receipts. It adds 1 proofs. The original loading contexts returned the rewritten files after checking 16 embedded sequents in `Examples/mangoldt.ml`. [Download the 46,079-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-46079).

The prior source edition embeds 46,078 independently checked proofs across 455 original files and has 436 complete-file receipts. It adds 502 proofs. The original loading contexts returned the rewritten files after checking 223 embedded sequents in `Probability/clt.ml`, 192 embedded sequents in `Probability/distributions.ml`, 87 embedded sequents in `Probability/ergodic.ml`. [Download the 46,078-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-46078).

The prior source edition embeds 45,576 independently checked proofs across 452 original files and has 433 complete-file receipts. It adds 1 proofs. The original loading contexts returned the rewritten files after checking 25 embedded sequents in `EC/jacobian.ml`. [Download the 45,576-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-45576).

The prior source edition embeds 45,575 independently checked proofs across 452 original files and has 433 complete-file receipts. It adds 2 proofs. The original loading contexts returned the rewritten files after checking 336 embedded sequents in `Multivariate/canal.ml`. [Download the 45,575-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-45575).

The prior source edition embeds 45,573 independently checked proofs across 452 original files and has 433 complete-file receipts. It adds 15 proofs. The original loading contexts returned the rewritten files after checking 15 embedded sequents in `Examples/mangoldt.ml`. [Download the 45,573-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-45573).

The prior source edition embeds 45,558 independently checked proofs across 451 original files and has 432 complete-file receipts. It adds 3 proofs. The original loading contexts returned the rewritten files after checking 59 embedded sequents in `100/platonic.ml`. [Download the 45,558-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-45558).

The prior source edition embeds 45,555 independently checked proofs across 451 original files and has 432 complete-file receipts. It adds 32 proofs. The original loading contexts returned the rewritten files after checking 32 embedded sequents in `100/buffon.ml`. [Download the 45,555-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-45555).

The prior source edition embeds 45,523 independently checked proofs across 450 original files and has 431 complete-file receipts. It adds 20 proofs. The original loading contexts returned the rewritten files after checking 20 embedded sequents in `EC/edwards448.ml`. [Download the 45,523-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-45523).

The prior source edition embeds 45,503 independently checked proofs across 449 original files and has 430 complete-file receipts. It adds 2 proofs. The original loading contexts returned the rewritten files after checking 2 embedded sequents in `EC/computegroup.ml`. [Download the 45,503-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-45503).

The prior source edition embeds 45,501 independently checked proofs across 448 original files and has 429 complete-file receipts. It adds 1 proofs. The original loading contexts returned the rewritten files after checking 14 embedded sequents in `EC/weierstrass.ml`. [Download the 45,501-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-45501).

The prior source edition embeds 45,500 independently checked proofs across 448 original files and has 429 complete-file receipts. It adds 6 proofs. The original loading contexts returned the rewritten files after checking 67 embedded sequents in `100/dirichlet.ml`. [Download the 45,500-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-45500).

The prior source edition embeds 45,494 independently checked proofs across 448 original files and has 429 complete-file receipts. It ships the importer and native regression transcript identified in the release manifest. [Download the 45,494-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-45494-exporter-evidence).

The prior source edition embeds 45,494 independently checked proofs across 448 original files and has 429 complete-file receipts. It adds 1 proofs. The original loading contexts returned the rewritten files after checking 79 embedded sequents in `Probability/measure.ml`. [Download the 45,494-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-45494).

The prior source edition embeds 45,493 independently checked proofs across 448 original files and has 429 complete-file receipts. It adds 4 proofs. The original loading contexts returned the rewritten files after checking 283 embedded sequents in `Multivariate/flyspeck.ml`. [Download the 45,493-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-45493).

The prior source edition embeds 45,489 independently checked proofs across 448 original files and has 429 complete-file receipts. It adds 2 proofs. The original loading contexts returned the rewritten files after checking 97 embedded sequents in `Jordan/float.ml`. [Download the 45,489-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-45489).

The prior source edition embeds 45,487 independently checked proofs across 448 original files and has 429 complete-file receipts. It adds 728 proofs. The original loading contexts returned the rewritten files after checking 389 embedded sequents in `Probability/characteristic_functions.ml`, 339 embedded sequents in `Probability/martingale_convergence.ml`. [Download the 45,487-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-45487).

The prior source edition embeds 44,759 independently checked proofs across 446 original files and has 427 complete-file receipts. It adds 31 proofs. The original loading contexts returned the rewritten files after checking 105 embedded sequents in `Jordan/tactics_ext2.ml`. [Download the 44,759-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-44759).

The prior source edition embeds 44,728 independently checked proofs across 446 original files and has 427 complete-file receipts. It adds 15 proofs. The original loading contexts returned the rewritten files after checking 74 embedded sequents in `Jordan/tactics_ext2.ml`. [Download the 44,728-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-44728).

The prior source edition embeds 44,713 independently checked proofs across 446 original files and has 427 complete-file receipts. It adds 5 proofs. The original loading contexts returned the rewritten files after checking 66 embedded sequents in `Library/calc_real.ml`. [Download the 44,713-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-44713).

The prior source edition embeds 44,708 independently checked proofs across 446 original files and has 427 complete-file receipts. It adds 1 proofs. The original loading contexts returned the rewritten files after checking 117 embedded sequents in `Examples/cooper.ml`. [Download the 44,708-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-44708).

The prior source edition embeds 44,707 independently checked proofs across 446 original files and has 427 complete-file receipts. It adds 62 proofs. The original loading contexts returned the rewritten files after checking 5 embedded sequents in `EC/curve25519.ml`, 14 embedded sequents in `EC/wei25519.ml`, 16 embedded sequents in `EC/family25519.ml`, 27 embedded sequents in `EC/x25519.ml`. [Download the 44,707-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-44707).

The prior source edition embeds 44,645 independently checked proofs across 442 original files and has 423 complete-file receipts. It adds 36 proofs. The original loading contexts returned the rewritten files after checking 17 embedded sequents in `EC/secp256k1.ml`, 14 embedded sequents in `EC/ccsm2.ml`, 5 embedded sequents in `EC/edwards25519.ml`. [Download the 44,645-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-44645).

The prior source edition embeds 44,609 independently checked proofs across 439 original files and has 420 complete-file receipts. It adds 561 proofs. The original loading contexts returned the rewritten files after checking 479 embedded sequents in `Probability/expectation.ml`, 82 embedded sequents in `Probability/martingales.ml`. [Download the 44,609-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-44609).

The prior source edition embeds 44,048 independently checked proofs across 437 original files and has 418 complete-file receipts. It adds 1 proofs. The original loading contexts returned the rewritten files after checking 24 embedded sequents in `Library/bitmatch.ml`. [Download the 44,048-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-44048).

The prior source edition embeds 44,047 independently checked proofs across 437 original files and has 418 complete-file receipts. It adds 36 proofs. The original loading contexts returned the rewritten files after checking 207 embedded sequents in `Jordan/metric_spaces.ml`. [Download the 44,047-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-44047).

The prior source edition embeds 44,011 independently checked proofs across 437 original files and has 418 complete-file receipts. It adds 2 proofs. The original loading contexts returned the rewritten files after checking 116 embedded sequents in `Examples/cooper.ml`. [Download the 44,011-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-44011).

The prior source edition embeds 44,009 independently checked proofs across 437 original files and has 418 complete-file receipts. It adds 42 proofs. The original loading contexts returned the rewritten files after checking 61 embedded sequents in `100/dirichlet.ml`. [Download the 44,009-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-44009).

The prior source edition embeds 43,967 independently checked proofs across 437 original files and has 418 complete-file receipts. It adds 43 proofs. The original loading contexts returned the rewritten files after checking 13 embedded sequents in `EC/nistp521.ml`, 15 embedded sequents in `EC/secp192k1.ml`, 15 embedded sequents in `EC/secp224k1.ml`. [Download the 43,967-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-43967).

The prior source edition embeds 43,924 independently checked proofs across 434 original files and has 415 complete-file receipts. It adds 10 proofs. The original loading contexts returned the rewritten files after checking 83 embedded sequents in `Jordan/misc_defs_and_lemmas.ml`. [Download the 43,924-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-43924).

The prior source edition embeds 43,914 independently checked proofs across 434 original files and has 415 complete-file receipts. It adds 39 proofs. The original loading contexts returned the rewritten files after checking 39 embedded sequents in `100/constructible.ml`. [Download the 43,914-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-43914).

The prior source edition embeds 43,875 independently checked proofs across 433 original files and has 414 complete-file receipts. It adds 17 proofs. The original loading contexts returned the rewritten files after checking 19 embedded sequents in `100/dirichlet.ml`. [Download the 43,875-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-43875).

The prior source edition embeds 43,858 independently checked proofs across 433 original files and has 414 complete-file receipts. It adds 5 proofs. The original loading contexts returned the rewritten files after checking 858 embedded sequents in `Library/words.ml`. [Download the 43,858-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-43858).

The prior source edition embeds 43,853 independently checked proofs across 433 original files and has 414 complete-file receipts. It adds 2 proofs. The original loading contexts returned the rewritten files after checking 2 embedded sequents in `100/dirichlet.ml`. [Download the 43,853-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-43853).

The prior source edition embeds 43,851 independently checked proofs across 432 original files and has 413 complete-file receipts. It adds 43 proofs. The original loading contexts returned the rewritten files after checking 853 embedded sequents in `Library/words.ml`. [Download the 43,851-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-43851).

The prior source edition embeds 43,808 independently checked proofs across 432 original files and has 413 complete-file receipts. It adds 44 proofs. Original fresh HOL sessions returned the rewritten ranges with 44 sequents matched in `Examples/apery.ml`. [Download the 43,808-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-43808).

The prior source edition embeds 43,764 independently checked proofs across 431 original files and has 413 complete-file receipts. It adds 357 proofs. The original loading contexts returned the rewritten files after checking 1,028 embedded sequents in `Jordan/jordan_curve_theorem.ml`. [Download the 43,764-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-43764).

The prior source edition embeds 43,407 independently checked proofs across 431 original files and has 413 complete-file receipts. It adds 279 proofs. The original loading contexts returned the rewritten files after checking 279 embedded sequents in `Multivariate/flyspeck.ml`. [Download the 43,407-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-43407).

The prior source edition embeds 43,128 independently checked proofs across 430 original files and has 412 complete-file receipts. It adds 1 proofs. The original loading contexts returned the rewritten files after checking 40 embedded sequents in `100/independence.ml`. [Download the 43,128-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-43128).

The prior source edition embeds 43,127 independently checked proofs across 430 original files and has 412 complete-file receipts. It adds 4 proofs. The original loading contexts returned the rewritten files after checking 68 embedded sequents in `WZ/wz.ml`. [Download the 43,127-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-43127).

The prior source edition embeds 43,123 independently checked proofs across 430 original files and has 412 complete-file receipts. It adds 4 proofs. The original loading contexts returned the rewritten files after checking 43 embedded sequents in `Library/pratt.ml`, 31 embedded sequents in `Complex/quelim.ml`, 3 embedded sequents in `Rqe/lift_qelim.ml`. [Download the 43,123-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-43123).

The prior source edition embeds 43,119 independently checked proofs across 430 original files and has 412 complete-file receipts. It adds 64 proofs. The original loading contexts returned the rewritten files after checking 64 embedded sequents in `WZ/wz.ml`. [Download the 43,119-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-43119).

The prior source edition embeds 43,055 independently checked proofs across 429 original files and has 411 complete-file receipts. It adds 13 proofs. The original loading contexts returned the rewritten files after checking 13 embedded sequents in `EC/nistp384.ml`. [Download the 43,055-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-43055).

The prior source edition embeds 43,042 independently checked proofs across 428 original files and has 410 complete-file receipts. It adds 718 proofs. The original loading contexts returned the rewritten files after checking 718 embedded sequents in `Multivariate/transcendentals.ml`. [Download the 43,042-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-43042).

The prior source edition embeds 42,324 independently checked proofs across 427 original files and has 409 complete-file receipts. It adds 73 proofs. The original loading contexts returned the rewritten files after checking 38 embedded sequents in `Probability/independence.ml`, 35 embedded sequents in `Probability/random_variables.ml`. [Download the 42,324-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-42324).

The prior source edition embeds 42,251 independently checked proofs across 425 original files and has 407 complete-file receipts. It adds 3 proofs. The original loading contexts returned the rewritten files after checking 69 embedded sequents in `Examples/pell.ml`, 23 embedded sequents in `Library/bitmatch.ml`. [Download the 42,251-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-42251).

The prior source edition embeds 42,248 independently checked proofs across 425 original files and has 407 complete-file receipts. It adds 71 proofs. The original loading contexts returned the rewritten files after checking 71 embedded sequents in `100/pnt.ml`. [Download the 42,248-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-42248).

The prior source edition embeds 42,177 independently checked proofs across 424 original files and has 406 complete-file receipts. It adds 56 proofs. The original loading contexts returned the rewritten files after checking 56 embedded sequents in `100/platonic.ml`. [Download the 42,177-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-42177).

The prior source edition embeds 42,121 independently checked proofs across 423 original files and has 405 complete-file receipts. It adds 3 proofs. The original loading contexts returned the rewritten files after checking 34 embedded sequents in `100/bernoulli.ml`, 201 embedded sequents in `Library/pocklington.ml`, 156 embedded sequents in `Library/matroids.ml`. [Download the 42,121-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-42121).

The prior source edition embeds 42,118 independently checked proofs across 423 original files and has 405 complete-file receipts. It adds 7 proofs. The original loading contexts returned the rewritten files after checking 7 embedded sequents in `100/isoperimetric.ml`. [Download the 42,118-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-42118).

The prior source edition embeds 42,111 independently checked proofs across 422 original files and has 404 complete-file receipts. It adds 349 proofs. The original loading contexts returned the rewritten files after checking 334 embedded sequents in `Multivariate/canal.ml`, 15 embedded sequents in `EC/nistp256.ml`. [Download the 42,111-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-42111).

The prior source edition embeds 41,762 independently checked proofs across 420 original files and has 402 complete-file receipts. It adds 1 proofs. The original loading contexts returned the rewritten files after checking 85 embedded sequents in `100/piseries.ml`. [Download the 41,762-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-41762).

The prior source edition embeds 41,761 independently checked proofs across 420 original files and has 402 complete-file receipts. It adds 453 proofs. The original loading contexts returned the rewritten files after checking 78 embedded sequents in `Probability/measure.ml`, 375 embedded sequents in `Multivariate/degree.ml`, 37 embedded sequents in `realarith.ml`, 108 embedded sequents in `lists.ml`, 186 embedded sequents in `realax.ml`, 24 embedded sequents in `calc_int.ml`, 329 embedded sequents in `real.ml`, 30 embedded sequents in `calc_rat.ml`. [Download the 41,761-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-41761).

The prior source edition embeds 41,308 independently checked proofs across 418 original files and has 394 complete-file receipts. It adds 109 proofs. The original loading contexts returned the rewritten files after checking 109 embedded sequents in `100/green.ml`. [Download the 41,308-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-41308).

The prior source edition embeds 41,199 independently checked proofs across 417 original files and has 393 complete-file receipts. It adds 201 proofs. The original loading contexts returned the rewritten files after checking 201 embedded sequents in `Multivariate/derivatives.ml`. [Download the 41,199-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-41199).

The prior source edition embeds 40,998 independently checked proofs across 416 original files and has 392 complete-file receipts. It adds 30 proofs. The original loading contexts returned the rewritten files after checking 15 embedded sequents in `EC/nistp192.ml`, 15 embedded sequents in `EC/nistp224.ml`. [Download the 40,998-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-40998).

The prior source edition embeds 40,968 independently checked proofs across 414 original files and has 390 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 495 embedded sequents in `int.ml`, 612 embedded sequents in `sets.ml`, 319 embedded sequents in `iterate.ml`, 92 embedded sequents in `cart.ml`. [Download the 40,968-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-40968-core-int-through-cart-original-bootstrap).

The prior source edition embeds 40,968 independently checked proofs across 414 original files and has 386 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 30 embedded sequents in `Model/semantics.ml`, 49 embedded sequents in `Logic/fole.ml`, 31 embedded sequents in `Logic/skolem.ml`. [Download the 40,968-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-40968-ranked-model-and-logic-proof-typing).

The prior source edition embeds 40,968 independently checked proofs across 414 original files and has 386 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 33 embedded sequents in `define.ml`. [Download the 40,968-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-40968-define-bootstrap-recursion-repair).

The prior source edition embeds 40,968 independently checked proofs across 414 original files and has 385 complete-file receipts. It adds 74 proofs. The original loading contexts returned the rewritten files after checking 74 embedded sequents in `Multivariate/gamma.ml`. [Download the 40,968-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-40968).

The prior source edition embeds 40,894 independently checked proofs across 413 original files and has 384 complete-file receipts. It adds 2 proofs. The original loading contexts returned the rewritten files after checking 467 embedded sequents in `Multivariate/cauchy.ml`. [Download the 40,894-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-40894).

The prior source edition embeds 40,892 independently checked proofs across 413 original files and has 384 complete-file receipts. It adds 2 proofs. The original loading contexts returned the rewritten files after checking 2 embedded sequents in `Boyer_Moore/make.ml`. [Download the 40,892-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-40892).

The prior source edition embeds 40,890 independently checked proofs across 412 original files and has 383 complete-file receipts. It adds 39 proofs. The original loading contexts returned the rewritten files after checking 39 embedded sequents in `100/independence.ml`. [Download the 40,890-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-40890).

The prior source edition embeds 40,851 independently checked proofs across 411 original files and has 382 complete-file receipts. It adds 264 proofs. The original loading contexts returned the rewritten files after checking 671 embedded sequents in `Jordan/jordan_curve_theorem.ml`. [Download the 40,851-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-40851).

The prior source edition embeds 40,587 independently checked proofs across 411 original files and has 382 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 2,443 embedded sequents in `Multivariate/topology.ml`. [Download the 40,587-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-40587-topology-ranked-proof-typing).

The prior source edition embeds 40,587 independently checked proofs across 411 original files and has 382 complete-file receipts. It adds 1 proofs. The original loading contexts returned the rewritten files after checking 352 embedded sequents in `Multivariate/polytope.ml`. [Download the 40,587-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-40587).

The prior source edition embeds 40,586 independently checked proofs across 411 original files and has 382 complete-file receipts. It adds 12 proofs. The original loading contexts returned the rewritten files after checking 12 embedded sequents in `Examples/misiurewicz.ml`. [Download the 40,586-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-40586).

The prior source edition embeds 40,574 independently checked proofs across 410 original files and has 381 complete-file receipts. It adds 465 proofs. The original loading contexts returned the rewritten files after checking 465 embedded sequents in `Multivariate/cauchy.ml`. [Download the 40,574-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-40574).

The prior source edition embeds 40,109 independently checked proofs across 409 original files and has 380 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 1,207 embedded sequents in `Library/grouptheory.ml`, 2,062 embedded sequents in `Library/ringtheory.ml`. [Download the 40,109-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-40109-algebra-ranked-proof-typing).

The prior source edition embeds 40,109 independently checked proofs across 409 original files and has 380 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 1 embedded sequents in `Formal_ineqs/taylor/m_taylor.hl`, 31 embedded sequents in `Formal_ineqs/taylor/m_taylor_arith.hl`, 10 embedded sequents in `Formal_ineqs/trig/exp_log.hl`, 15 embedded sequents in `Formal_ineqs/trig/sin_cos.hl`, 21 embedded sequents in `Formal_ineqs/verifier/m_verifier.hl`. [Download the 40,109-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-40109-formal-inequalities-original-driver-receipts).

The prior source edition embeds 40,109 independently checked proofs across 409 original files and has 375 complete-file receipts. It adds 140 proofs. The original loading contexts returned the rewritten files after checking 140 embedded sequents in `Multivariate/moretop.ml`. [Download the 40,109-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-40109).

The prior source edition embeds 39,969 independently checked proofs across 408 original files and has 374 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 4 embedded sequents in `100/chords.ml`. [Download the 39,969-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-39969-chords-power-of-point-original-context).

The prior source edition embeds 39,969 independently checked proofs across 408 original files and has 373 complete-file receipts. It adds 1 proofs. The original loading contexts returned the rewritten files after checking 1 embedded sequents in `Examples/mizar.ml`. [Download the 39,969-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-39969).

The prior source edition embeds 39,968 independently checked proofs across 407 original files and has 372 complete-file receipts. It adds 1 proofs. The original loading contexts returned the rewritten files after checking 351 embedded sequents in `Multivariate/polytope.ml`. [Download the 39,968-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-39968).

The prior source edition embeds 39,967 independently checked proofs across 407 original files and has 372 complete-file receipts. It adds 8 proofs. The original loading contexts returned the rewritten files after checking 756 embedded sequents in `Multivariate/measure.ml`. [Download the 39,967-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-39967).

The prior source edition embeds 39,959 independently checked proofs across 407 original files and has 372 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 3 embedded sequents in `Examples/sylvester_gallai.ml`. [Download the 39,959-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-39959-short-convex-articles-original-context).

The prior source edition embeds 39,959 independently checked proofs across 407 original files and has 371 complete-file receipts. It adds 1 proofs. The original loading contexts returned the rewritten files after checking 350 embedded sequents in `Multivariate/polytope.ml`. [Download the 39,959-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-39959).

The prior source edition embeds 39,958 independently checked proofs across 407 original files and has 371 complete-file receipts. It adds 2 proofs. The original loading contexts returned the rewritten files after checking 349 embedded sequents in `Multivariate/polytope.ml`. [Download the 39,958-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-39958).

The prior source edition embeds 39,956 independently checked proofs across 407 original files and has 371 complete-file receipts. It adds 347 proofs. The original loading contexts returned the rewritten files after checking 347 embedded sequents in `Multivariate/polytope.ml`. [Download the 39,956-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-39956).

The prior source edition embeds 39,609 independently checked proofs across 406 original files and has 370 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 19 embedded sequents in `Examples/miller_rabin.ml`. [Download the 39,609-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-39609-miller-rabin-original-context).

The prior source edition embeds 39,609 independently checked proofs across 406 original files and has 369 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 28 embedded sequents in `Examples/inverse_bug_puzzle_tac.ml`, 29 embedded sequents in `RichterHilbertAxiomGeometry/inverse_bug_puzzle_read.ml`. [Download the 39,609-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-39609-inverse-bug-puzzles-original-context).

The prior source edition embeds 39,609 independently checked proofs across 406 original files and has 367 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 53 embedded sequents in `Arithmetic/fol.ml`, 35 embedded sequents in `Arithmetic/definability.ml`, 24 embedded sequents in `Arithmetic/tarski.ml`, 48 embedded sequents in `Arithmetic/arithprov.ml`, 44 embedded sequents in `Arithmetic/godel.ml`, 110 embedded sequents in `Arithmetic/derived.ml`, 52 embedded sequents in `Arithmetic/sigmacomplete.ml`. [Download the 39,609-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-39609-arithmetic-whole-source-from-core).

The prior source edition embeds 39,609 independently checked proofs across 406 original files and has 367 complete-file receipts. It adds 3 proofs. The original loading contexts returned the rewritten files after checking 322 embedded sequents in `Multivariate/homology.ml`. [Download the 39,609-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-39609).

The prior source edition embeds 39,606 independently checked proofs across 406 original files and has 367 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 2,443 embedded sequents in `Multivariate/topology.ml`. [Download the 39,606-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-39606-topology-conjunction-projections-readable).

The prior source edition embeds 39,606 independently checked proofs across 406 original files and has 367 complete-file receipts. It adds 16 proofs. The original loading contexts returned the rewritten files after checking 62 embedded sequents in `Formal_ineqs/trig/series.hl`, 31 embedded sequents in `Formal_ineqs/trig/atn.hl`, 17 embedded sequents in `Formal_ineqs/trig/matan.hl`. [Download the 39,606-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-39606).

The prior source edition embeds 39,590 independently checked proofs across 406 original files and has 365 complete-file receipts. It adds 748 proofs. The original loading contexts returned the rewritten files after checking 748 embedded sequents in `Multivariate/measure.ml`. [Download the 39,590-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-39590).

The prior source edition embeds 38,842 independently checked proofs across 405 original files and has 364 complete-file receipts. It adds 1 proofs. The original loading contexts returned the rewritten files after checking 319 embedded sequents in `Multivariate/homology.ml`. [Download the 38,842-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-38842).

The prior source edition embeds 38,841 independently checked proofs across 405 original files and has 364 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 2,443 embedded sequents in `Multivariate/topology.ml`. [Download the 38,841-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-38841-topology-homeomorphic-unrestricted-readable).

The prior source edition embeds 38,841 independently checked proofs across 405 original files and has 364 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 2,443 embedded sequents in `Multivariate/topology.ml`. [Download the 38,841-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-38841-topology-homeomorphic-readable).

The prior source edition embeds 38,841 independently checked proofs across 405 original files and has 364 complete-file receipts. It adds 165 proofs. The original loading contexts returned the rewritten files after checking 9 embedded sequents in `100/isosceles.ml`, 156 embedded sequents in `100/fourier.ml`. [Download the 38,841-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-38841).

The prior source edition embeds 38,676 independently checked proofs across 403 original files and has 362 complete-file receipts. It adds 318 proofs. The original loading contexts returned the rewritten files after checking 318 embedded sequents in `Multivariate/homology.ml`. [Download the 38,676-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-38676).

The prior source edition embeds 38,358 independently checked proofs across 402 original files and has 361 complete-file receipts. It adds 163 proofs. The original loading contexts returned the rewritten files after checking 16 embedded sequents in `EC/edmont.ml`, 20 embedded sequents in `EC/edwards.ml`, 17 embedded sequents in `EC/exprojective.ml`, 8 embedded sequents in `EC/formulary_jacobian.ml`, 5 embedded sequents in `EC/formulary_projective.ml`, 2 embedded sequents in `EC/formulary_xzprojective.ml`, 24 embedded sequents in `EC/jacobian.ml`, 15 embedded sequents in `EC/montgomery.ml`, 12 embedded sequents in `EC/montwe.ml`, 23 embedded sequents in `EC/projective.ml`, 13 embedded sequents in `EC/weierstrass.ml`, 8 embedded sequents in `EC/xzprojective.ml`. [Download the 38,358-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-38358).

The prior source edition embeds 38,195 independently checked proofs across 390 original files and has 349 complete-file receipts. It adds 56 proofs. The original loading contexts returned the rewritten files after checking 216 embedded sequents in `Geometric_Algebra/geometricalgebra.ml`. [Download the 38,195-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-38195).

The prior source edition embeds 38,139 independently checked proofs across 390 original files and has 349 complete-file receipts. It adds 55 proofs. Original fresh HOL sessions returned the rewritten ranges with 198 sequents matched in `Tutorial/all.ml`. [Download the 38,139-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-38139).

The prior source edition embeds 38,084 independently checked proofs across 390 original files and has 349 complete-file receipts. It adds 3 proofs. The original loading contexts returned the rewritten files after checking 1,800 embedded sequents in `Autoformalization/carleson.ml`. [Download the 38,084-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-38084).

The prior source edition embeds 38,081 independently checked proofs across 390 original files and has 349 complete-file receipts. It adds 41 proofs. The original loading contexts returned the rewritten files after checking 41 embedded sequents in `Geometric_Algebra/quaternions.ml`. [Download the 38,081-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-38081).

The prior source edition embeds 38,040 independently checked proofs across 389 original files and has 348 complete-file receipts. It adds 151 proofs. The original loading contexts returned the rewritten files after checking 157 embedded sequents in `Autoformalization/sarkovskii.ml`. [Download the 38,040-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-38040).

The prior source edition embeds 37,889 independently checked proofs across 389 original files and has 347 complete-file receipts. It adds 143 proofs. Original fresh HOL sessions returned the rewritten ranges with 143 sequents matched in `Tutorial/all.ml`. [Download the 37,889-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-37889).

The prior source edition embeds 37,746 independently checked proofs across 388 original files and has 347 complete-file receipts. It adds 27 proofs. The original loading contexts returned the rewritten files after checking 27 embedded sequents in `Multivariate/wlog_examples.ml`. [Download the 37,746-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-37746).

The prior source edition embeds 37,719 independently checked proofs across 387 original files and has 346 complete-file receipts. It adds 10 proofs. The original loading contexts returned the rewritten files after checking 59 embedded sequents in `Multivariate/lpspaces.ml`. [Download the 37,719-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-37719).

The prior source edition embeds 37,709 independently checked proofs across 387 original files and has 346 complete-file receipts. It adds 958 proofs. The original loading contexts returned the rewritten files after checking 958 embedded sequents in `100/transcendence.ml`. [Download the 37,709-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-37709).

The prior source edition embeds 36,751 independently checked proofs across 386 original files and has 345 complete-file receipts. It adds 19 proofs. The original loading contexts returned the rewritten files after checking 19 embedded sequents in `Multivariate/wlog.ml`. [Download the 36,751-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-36751).

The prior source edition embeds 36,732 independently checked proofs across 385 original files and has 344 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 2,443 embedded sequents in `Multivariate/topology.ml`. [Download the 36,732-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-36732-topology-count-ranked).

The prior source edition embeds 36,732 independently checked proofs across 385 original files and has 344 complete-file receipts. It adds 5 proofs. The original loading contexts returned the rewritten files after checking 1 embedded sequents in `100/heron.ml`, 4 embedded sequents in `100/minkowski.ml`. [Download the 36,732-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-36732).

The prior source edition embeds 36,727 independently checked proofs across 383 original files and has 342 complete-file receipts. It adds 7 proofs. The original loading contexts returned the rewritten files after checking 1 embedded sequents in `Examples/borsuk.ml`, 6 embedded sequents in `Examples/division_algebras.ml`. [Download the 36,727-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-36727).

The prior source edition embeds 36,720 independently checked proofs across 381 original files and has 340 complete-file receipts. It adds 12 proofs. The original loading contexts returned the rewritten files after checking 11 embedded sequents in `Multivariate/tarski.ml`, 4 embedded sequents in `100/feuerbach.ml`. [Download the 36,720-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-36720).

The prior source edition embeds 36,708 independently checked proofs across 380 original files and has 338 complete-file receipts. It adds audited typing counts per proof and source file, per-symbol frequencies, and a snapshot history. [Download the 36,708-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-36708-typing-stats).

The prior source edition embeds 36,708 independently checked proofs across 380 original files and has 338 complete-file receipts. It adds 325 proofs. The original loading contexts returned the rewritten files after checking 3 embedded sequents in `Functionspaces/utils.ml`, 309 embedded sequents in `Functionspaces/cfunspace.ml`, 13 embedded sequents in `Functionspaces/L2.ml`. [Download the 36,708-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-36708).

The prior source edition embeds 36,383 independently checked proofs across 377 original files and has 335 complete-file receipts. It adds 1 proofs. The original loading contexts returned the rewritten files after checking 19 embedded sequents in `Examples/solovay.ml`. [Download the 36,383-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-36383).

The prior source edition embeds 36,382 independently checked proofs across 377 original files and has 335 complete-file receipts. It adds 1,351 proofs. The original loading contexts returned the rewritten files after checking 1,351 embedded sequents in `Multivariate/realanalysis.ml`. [Download the 36,382-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-36382).

The prior source edition embeds 35,031 independently checked proofs across 376 original files and has 334 complete-file receipts. It adds 1,797 proofs. The original loading contexts returned the rewritten files after checking 1,797 embedded sequents in `Autoformalization/carleson.ml`. [Download the 35,031-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-35031).

The prior source edition embeds 33,234 independently checked proofs across 375 original files and has 333 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 2,443 embedded sequents in `Multivariate/topology.ml`. [Download the 33,234-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-33234-topology-cofactor-types).

The prior source edition embeds 33,234 independently checked proofs across 375 original files and has 333 complete-file receipts. It adds 6 proofs. The original loading contexts returned the rewritten files after checking 171 embedded sequents in `Jordan/metric_spaces.ml`, 73 embedded sequents in `Jordan/misc_defs_and_lemmas.ml`. [Download the 33,234-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-33234).

The prior source edition embeds 33,228 independently checked proofs across 375 original files and has 331 complete-file receipts. It adds 17 proofs. The original loading contexts returned the rewritten files after checking 17 embedded sequents in `Library/rabin_test.ml`. [Download the 33,228-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-33228).

The prior source edition embeds 33,211 independently checked proofs across 374 original files and has 330 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 2,443 embedded sequents in `Multivariate/topology.ml`. [Download the 33,211-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-33211-topology-ranked-types).

The prior source edition embeds 33,211 independently checked proofs across 374 original files and has 330 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 2,443 embedded sequents in `Multivariate/topology.ml`. [Download the 33,211-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-33211-topology-visible-types).

The prior source edition embeds 33,211 independently checked proofs across 374 original files and has 330 complete-file receipts. It adds 863 proofs. The original loading contexts returned the rewritten files after checking 863 embedded sequents in `Multivariate/integration.ml`. [Download the 33,211-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-33211).

The prior source edition embeds 32,348 independently checked proofs across 373 original files and has 329 complete-file receipts. It adds 6 proofs. The original loading contexts returned the rewritten files after checking 2,454 embedded sequents in `Multivariate/metric.ml`, 145 embedded sequents in `Rqe/work_thms.ml`. [Download the 32,348-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-32348).

The prior source edition embeds 32,342 independently checked proofs across 373 original files and has 329 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 48 embedded sequents in `GL/completeness.ml`. [Download the 32,342-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-32342-gl-types).

The prior source edition embeds 32,342 independently checked proofs across 373 original files and has 329 complete-file receipts. It adds 3 proofs. The original loading contexts returned the rewritten files after checking 39 embedded sequents in `100/desargues.ml`, 44 embedded sequents in `100/pascal.ml`, 192 embedded sequents in `Quaternions/quaternion.hl`. [Download the 32,342-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-32342).

The prior source edition embeds 32,339 independently checked proofs across 373 original files and has 329 complete-file receipts. It adds 1,028 proofs. The original loading contexts returned the rewritten files after checking 1,028 embedded sequents in `Multivariate/paths.ml`. [Download the 32,339-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-32339).

The prior source edition embeds 31,311 independently checked proofs across 372 original files and has 328 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 20 embedded sequents in `100/friendship.ml`. [Download the 31,311-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-31311-friendship-types).

The prior source edition embeds 31,311 independently checked proofs across 372 original files and has 328 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 2,443 embedded sequents in `Multivariate/topology.ml`. [Download the 31,311-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-31311-topology-binders).

The prior source edition embeds 31,311 independently checked proofs across 372 original files and has 328 complete-file receipts. It adds 23 proofs. The original loading contexts returned the rewritten files after checking 810 embedded sequents in `Library/words.ml`, 9 embedded sequents in `EC/excluderoots.ml`. [Download the 31,311-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-31311).

The prior source edition embeds 31,288 independently checked proofs across 371 original files and has 327 complete-file receipts. It adds 341 proofs. The original loading contexts returned the rewritten files after checking 341 embedded sequents in `Autoformalization/fourier_transform.ml`. [Download the 31,288-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-31288).

The prior source edition embeds 30,947 independently checked proofs across 370 original files and has 326 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 2,443 embedded sequents in `Multivariate/topology.ml`, 4 embedded sequents in `100/thales.ml`, 7 embedded sequents in `100/ceva.ml`. [Download the 30,947-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-30947-topology-geometry).

The prior source edition embeds 30,947 independently checked proofs across 370 original files and has 324 complete-file receipts. It adds 307 proofs. The original loading contexts returned the rewritten files after checking 307 embedded sequents in `Multivariate/complexes.ml`. [Download the 30,947-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-30947).

The prior source edition embeds 30,640 independently checked proofs across 369 original files and has 323 complete-file receipts. It adds 0 proofs. The original loading contexts returned the rewritten files after checking 9 embedded sequents in `100/fta.ml`, 24 embedded sequents in `100/ballot.ml`. [Download the 30,640-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-30640-prominent).

The prior source edition embeds 30,640 independently checked proofs across 369 original files and has 323 complete-file receipts. It adds 707 proofs. The original loading contexts returned the rewritten files after checking 785 embedded sequents in `Divstep/hull_light.ml`, 40 embedded sequents in `Multivariate/cross.ml`. [Download the 30,640-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-30640).

The prior source edition embeds 29,933 independently checked proofs across 368 original files and has 322 complete-file receipts. It adds 4 proofs. The original loading contexts returned the rewritten files after checking 2,452 embedded sequents in `Multivariate/metric.ml`. [Download the 29,933-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-29933).

The prior source edition embeds 29,929 independently checked proofs across 368 original files and has 322 complete-file receipts. It adds 75 proofs. The original loading contexts returned the rewritten files after checking 40 embedded sequents in `100/pick.ml`, 35 embedded sequents in `Multivariate/paracompact.ml`. [Download the 29,929-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-29929).

The prior source edition embeds 29,854 independently checked proofs across 366 original files and has 320 complete-file receipts. It adds 277 proofs. The original loading contexts returned the rewritten files after checking 64 embedded sequents in `Multivariate/clifford.ml`, 160 embedded sequents in `Geometric_Algebra/geometricalgebra.ml`, 53 embedded sequents in `100/polyhedron.ml`. [Download the 29,854-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-29854).

The prior source edition embeds 29,577 independently checked proofs across 363 original files and has 317 complete-file receipts. It adds 2,434 proofs. The original loading contexts returned the rewritten files after checking 2,448 embedded sequents in `Multivariate/metric.ml`, 2,443 embedded sequents in `Multivariate/topology.ml`, 273 embedded sequents in `Multivariate/cvectors.ml`, 319 embedded sequents in `Multivariate/determinants.ml`, 913 embedded sequents in `Multivariate/convex.ml`. [Download the 29,577-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-29577).

The prior source edition embeds 27,143 independently checked proofs across 361 original files and has 315 complete-file receipts. The original topology loader returned after matching all 2,439 embedded sequents, including seven new proofs. An original real-analysis dependency load served 7 additional whole-file checks. [Download the 27,143-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-27143).

The 27,136-proof source edition embeds 27,136 independently checked proofs across 361 original files and has 308 complete-file receipts. The rewritten field theory returned in its original loader with all 344 embedded sequents matched, including `FINITELY_GENERATED_EXTENSION_TRANS_EQ` and its two local lemmas. All 333 detected literal proof calls are covered. [Download the 27,136-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-27136).

The 27,133-proof source edition embeds 27,133 independently checked proofs across 361 original files and has 308 complete-file receipts. The original Formal Inequalities driver returned the two rewritten Taylor theory files after matching 447 and 449 embedded sequents. This edition adds 895 Taylor proofs. The [completed driver receipt](handoff/evidence/taylor-rewritten-driver-complete.json) includes the four original load commands and the final transcript digest. [Download the 27,133-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-27133).

The 26,238-proof source edition embeds 26,238 independently checked proofs across 360 original files and has 306 complete-file receipts. The original loader for `Examples/padics.ml` matched all 61 embedded sequents and returned the complete file. The evidence index records source excerpts and byte ranges for 16 OCaml grammar extensions and one Miz3 template that the HOL proof-call scanner cannot parse. [Download the 26,238-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-26238).

The 26,177-proof source edition embeds 26,177 independently checked proofs across 359 original files and has 305 complete-file receipts. The original ring theory loader matched all 2,062 embedded sequents, including eleven additional local proofs. The remaining literal proof call is inside the runtime generator `MONOMIAL_RULE`; the evidence index links it to the original source and loader transcript. [Download the 26,177-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-26177).

The 26,166-proof source edition embeds 26,166 independently checked proofs across 359 original files and has 305 complete-file receipts. The original loader for `Library/fieldtheory.ml` matched all 341 embedded sequents and returned the complete file. It retains `FINITELY_GENERATED_EXTENSION_TRANS_EQ` and its two local proofs after the outer proof timed out at 180 seconds. [Download the 26,166-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-26166).

The 25,825-proof source edition embeds 25,825 proofs across 358 files and has 304 complete-file receipts. The original topology and complex-vector loaders returned after matching 2,432 and 261 embedded sequents. The original tutorial driver returned three rewritten files after checking all 37 embedded proofs. The evidence index for all 677 original files includes byte ranges and original call hashes for retained literal proofs. [Download the 25,825-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-25825).

The 24,884-proof edition checked all 1,262 embedded sequents in `Multivariate/metric.ml` and five proofs in `100/circle.ml` in their original full-file loads. [Download the 24,884-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-24884).

The 24,031-proof edition checked all 1,207 embedded group proofs, 2,051 ring proofs, and 1,281 Richter proofs in their original full-file loads. The group count includes the witness used to define the group type. `Arithmetic/pa.ml` and `Rqe/testform_thms.ml` also returned through their original drivers. [Download the 24,031-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-24031).

The 24,027-proof edition checked all 2,051 embedded ring sequents, including `EISENSTEIN_IRREDUCIBILITY_GEN` and its two local lemmas. The Richter article returned with 1,278 embedded sequents. The evidence index records each retained literal proof call with its original byte range and enclosing binding. [Download the 24,027-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-24027).

The 23,853-proof edition checked all 2,039 embedded ring sequents, including four localization bindings, plus 81 Desargues and Pascal proofs and 67 proofs across four trigonometric evaluation files. Desargues and Pascal shared the original `Multivariate/cross.ml` load. [Download the 23,853-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-23853).

The 23,701-proof edition checked 1,116 original sequents in `RichterHilbertAxiomGeometry/from_topology.ml`, including all three bindings with documented compatibility repairs. It also checked the rewritten `theorems.ml`, `Examples/complexpolygon.ml`, `100/ptolemy.ml` and `100/cosine.ml` in their original loading contexts. [Download the 23,701-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-23701).

The 22,558-proof edition added 301 original sequents across the seven rewritten files returned by the Quaternions driver. The checks for `100/cayley_hamilton.ml` and `Multivariate/cvectors.ml` matched 16 and 205 original sequents and shared the original `Multivariate/complexes.ml` load. [Download the 22,558-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-22558).

The 22,036-proof edition checked all 1,547 embedded sequents in `Multivariate/topology.ml` and 1,206 in `Library/grouptheory.ml`. The original loaders for `Library/modmul_group.ml` and `Library/symmetric_group.ml` returned after checking 13 and 25 embedded proofs. [Download the 22,036-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-22036).

The 21,235-proof edition checked all 2,035 embedded sequents in the complete rewritten `Library/ringtheory.ml`. [Download the 21,235-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-21235).

The 20,909-proof edition added the first 787 topology proofs. The original loader returned all of `Multivariate/topology.ml` after matching those embedded original sequents. [Download the 20,909-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-20909).

The 19,320-proof edition checked all 1,203 embedded original sequents in `Library/grouptheory.ml`. It added `GROUP_PRODUCT_MUL`, `GROUP_DIRECT_LIMIT`, `SCHREIER_TRANSVERSAL_LEMMA` and `FOUR_LEMMA_MONO`. [Download the 19,320-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-19320).

The 19,316-proof edition added 15 group-theory proofs and a structured proof of `CARD_CYCLIC_SUBGROUP_ORDER`. [Download the 19,316-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-19316).

Checkpoint part `native-016.zip` adds 26 native archives with 926 independent proof-text checks from algebra, topology and geometry. These include four group-theory retries and exact-sequent repairs for `RING_SUM_SWAP` and `RING_PRODUCT_SWAP`. It also restores 16 historical runtime modules by SHA-256. The [runtime recovery report](handoff/evidence/runtime-recovery-19316.json) identifies 883 outstanding attempts with their recorded producer runtime restored and records the 18 attempts where the producer manifest or some module bytes are still missing.

Checkpoint part `native-017.zip` adds 18 native archives with 813 independent checks, including the two Sylow lemmas, 302 Quaternions positions and 67 trigonometric evaluation positions. The source-edition ledger records whole-file verification separately.

Checkpoint part `native-018.zip` adds nine native archives with 445 independent checks. The [complete ring inventory](handoff/evidence/ring-inventory.json) accounts for all 2,161 original positions with 2,035 independent proofs, 112 declarations, ten timeouts and four unsupported binding shapes.

Checkpoint part `native-019.zip` adds 44 independent Pascal checks and 96 additional topology checks.

Checkpoint part `native-020.zip` adds 176 independent checks from topology and two group-theory extensions. It includes the first seven declaration batches from the repaired Richter loader, which matched the serialized sequents of all 894 previously checked prefix proofs.

Checkpoint part `native-021.zip` adds 230 independent checks, including `SYLOW_THEOREM_COUNT_MOD`, its two local lemmas, and 131 proofs from the repaired Richter article.

Checkpoint part `native-022.zip` adds 282 independent checks, including all four ring localization bindings and the local implication rewrite theorem in `theorems.ml`. Checkpoint part `native-023.zip` adds 105 checks, including nine ring retries and the first additional metric proof. The metric run matched and reused all 414 earlier checked metric sequents.

Checkpoint part `native-024.zip` adds 112 independent checks from Richter, metric spaces and topology.

Checkpoint part `native-025.zip` adds 464 independent checks, including `EISENSTEIN_IRREDUCIBILITY_GEN`, its two local lemmas, and 461 topology and metric-space proofs. All 11,527 checkpoint members passed a restore audit.

Checkpoint part `native-026.zip` adds 495 independent checks, including the three Richter retries, 53 polyhedron bindings, and 439 topology and metric-space proofs. All 11,540 checkpoint members passed a restore audit.

Checkpoint part `native-027.zip` adds 895 independent checks, including 56 complex-vector bindings and the local witness used to define the group type. Checkpoint part `native-028.zip` adds 1,358 more, including 895 Taylor proofs read back in the original `Formal_ineqs/make-ineqs` context. All 11,579 checkpoint members passed a restore audit.

Checkpoint part `native-029.zip` adds 240 independent checks, including eight eager local ring proofs. All 11,588 checkpoint members passed a restore audit.

Checkpoint part `native-030.zip` adds 634 independent checks, including three more eager local ring proofs, nine complex-vector retries and the final field-theory batch. All 11,609 checkpoint members passed a restore audit.

Checkpoint part `native-031.zip` adds 344 independent checks, including 61 p-adic proofs, 143 convexity proofs and 139 metric proofs. A source-prefix smoke test records its original and repaired prefix hashes and the independent proof receipt. All 11,624 checkpoint members passed a restore audit.

Checkpoint part `native-032.zip` adds 111 independent checks. It includes eight of ten topology retries and records the two attempts that still timed out. All 11,628 checkpoint members passed a restore audit.

Checkpoint part `native-033.zip` adds 184 independent checks. It includes the three remaining field theory proofs, the three remaining complex-vector binding retries, and new path and metric-space batches. All 11,640 checkpoint members passed a restore audit.

Checkpoint part `native-034.zip` adds 227 independent checks and the parser offsets for the local initializers returned by the Baire topology tuple. All 11,647 checkpoint members passed a restore audit.

Checkpoint part `native-035.zip` adds 133 independent checks from integration, paths and metric spaces. All 11,650 checkpoint members passed a restore audit. The edition auditor now recomputes literal proof-call coverage and replacement byte totals against the pinned source and the actual released files.

Checkpoint part `native-036.zip` adds 282 independent checks. Its AGM smoke proof confirms that a shorter compatibility tactic preserves the independently checked original sequent and the parser offsets of the full original tactic. All 11,661 checkpoint members passed a restore audit.

Checkpoint part `native-037.zip` adds 296 independent checks, including the first determinant and Clifford algebra batches from the recovered workspace. All 11,672 checkpoint members passed a restore audit.

Checkpoint part `native-038.zip` adds the final 87 determinant checks in two batches. The finished import independently checked 319 of 330 original binding positions. All 11,674 checkpoint members passed a restore audit.

Checkpoint part `native-039.zip` adds 160 independently checked geometric algebra proofs. The original Clifford and geometric algebra imports shared the `Multivariate/vectors.ml` load. All 11,675 checkpoint members passed a restore audit.

Checkpoint part `native-040.zip` adds 94 from `Multivariate/paths.ml` after the original sequents matched the restored batch prefix. All 11,677 checkpoint members passed a restore audit.

Checkpoint part `native-041.zip` adds 95 independent checks, including 47 path proofs and 44 integration proofs. The other four prove the distance laws returned together from the quantified metric axioms. The [distance law receipt](handoff/evidence/metric-distance-projections.json) matches each independent proof to the original full sequent and records the exact prefix and runtime. All 11,683 checkpoint members passed a restore audit.

Checkpoint part `native-042.zip` adds 138 independent checks, including the first 47 real-analysis proofs, 48 integration proofs and 43 path proofs. All 11,687 checkpoint members passed a restore audit.

Checkpoint part `native-043.zip` adds 488 newly checked positions. It includes 160 local Divstep proofs read through `Divstep/make.ml`, 187 real-analysis proofs, 94 path proofs and 47 integration proofs. The production importer also rechecked the four previously sealed metric distance laws. All 11,703 checkpoint members passed a restore audit.

Checkpoint part `native-044.zip` adds 1,024 independent checks. The Fourier transform run checked all 341 recorded proof positions. The part also includes 40 cross-product proofs, 329 real-analysis proofs, 224 Divstep locals, 44 path proofs and 46 integration proofs. All 11,721 checkpoint members passed a restore audit.

Checkpoint part `native-045.zip` adds 923 independent checks. It contains the final 283 of the 667 newly checked Divstep locals, 325 Functionspaces proofs, 136 path proofs, 133 integration proofs and 46 real-analysis proofs. The regenerated Divstep hull source has 785 embedded proofs and is in its original whole-file recheck. All 11,738 checkpoint members passed a restore audit.

Checkpoint part `native-046.zip` rechecks the compact exports of two topology proofs against their full original sequents. The [topology replay receipt](handoff/evidence/topology-typing-replay.json) records the source prefix, proof digests, and typing counts. All 11,743 checkpoint members passed a restore audit.

Checkpoint part `native-047.zip` adds 535 independently checked proofs. It contains all 307 checked proofs from the complex-number library and new batches from paths, integration, measure, and real analysis. All 11,750 checkpoint members passed a restore audit.

Checkpoint part `native-048.zip` adds 365 independently checked proofs. It includes the latest multivariate batches and both successful original geometry loads with CSDP. The [geometry replay receipt](handoff/evidence/csdp-original-geometry-replay.json) matches all 11 existing Thales and Ceva proofs to the original sequents observed after one shared convexity load. All 11,760 checkpoint members passed a restore audit.

Checkpoint part `native-049.zip` records 355 independent proof checks. It includes the final path batches, more multivariate analysis, and compact replays of `FTA` and `VALID_COUNTINGS_SUC`. The [readability receipt](handoff/evidence/prominent-typing-replays.json) compares exact original sequents and proof sizes. The [binding replay smoke test](handoff/evidence/binding-replay-smoke.json) replays an archived AGM selector with its recorded source prefix, compatibility repair and runtime. All 11,773 checkpoint members passed a restore audit.

Checkpoint part `native-050.zip` records 93 independent proof checks. Both topology binder replays matched the published full HOL sequents in their original prefix. The [binder replay receipt](handoff/evidence/topology-binder-replay.json) tracks all three proof versions. All 11,778 checkpoint members passed a restore audit.

Checkpoint part `native-051.zip` adds 505 independently checked proofs. It includes the first 412 proofs from the transcendence series and further multivariate analysis. The restored `migration-evidence` directory records the three retained proof calls in the Rqe runtime function `LENGTH_N`, with original source offsets and its archived ordinary HOL signature. All 11,793 checkpoint members passed a restore audit.

Checkpoint part `native-052.zip` records 212 independently checked proofs. It includes 14 eagerly evaluated local proofs in the word conversion, nine in the cubic-root library, and additional analysis batches. The metric retry checked `NETLIMITS_SEQUENTIALLY` and preserved the original-position diagnostic for its sibling. All 11,805 checkpoint members passed a restore audit.

Checkpoint part `native-059.zip` records 731 independent proof receipts. It includes 17 Rabin-test proofs, 119 from the first Fifteen Theorem prefix, 233 further measure proofs, and 362 further transcendence proofs. A clean restore of all 59 parts verified 11,854 checkpoint members. The complete Fifteen Theorem run can reuse the saved prefix proofs after matching their original sequents.

The [Functionspaces source-position receipt](handoff/evidence/functionspaces-symmetric-original-position.json) records the first whole-file failure after 244 embedded checks. The standalone export cites `SYMMETRIC_TAC`, whose theorem table gains `II_COMMUTATOR_UNBOUNDED_HERM` immediately after the binding. The receipt records the original driver prefix, saved sequent, and diagnostic for the targeted replay.

The [topology inventory](handoff/evidence/topology-inventory.json) accounts for all 2,498 original positions in `Multivariate/topology.ml`. The native series independently checked 2,435 proofs and recorded 53 declarations and ten timeouts. Its byte ranges, batch archives, and ordered original dependencies are available in the restored checkpoint.

The [Taylor driver inventory](handoff/evidence/taylor-original-driver.json) records 895 independently checked proofs across two compiled Taylor sources and the producer and reader outcomes for the other 50 captured positions. Reproduce the capture with the original driver and its ordered roots. The two ordinary roles share the original `Multivariate/realanalysis.ml` load.

```bash
python3 "$STOCK/miz3/run_hol_miz3_corpus.py" --root "$STOCK" \
  --out "$STATE/taylor-driver-reproduction" --profile Formal_ineqs/make-ineqs \
  --entry-bindings-only --include-binding-directory Formal_ineqs/taylor/theory \
  --private-module-source Formal_ineqs/taylor/theory/multivariate_taylor-compiled.hl \
  --private-module-source Formal_ineqs/taylor/theory/taylor_interval-compiled.hl \
  --shared-first-need Multivariate/realanalysis.ml --ordinary-shared-parent \
  --profiles-at-once 1 --jobs 3 --seconds 360 --load-seconds 28800
```

The preceding edition adds 45 proofs in `Multivariate/specialtopologies.ml`. The original loading recipe returned the regenerated file after checking all 45 original sequents. [Download the 19,301-proof edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-19301).

The migration edition embeds 19,256 proofs. It adds `Arith_num.DIV_BASE` and `Arith_num.ZERO_EQ_ZERO` in `Formal_ineqs/arith/arith_num.hl`. An ordinary HOL process loaded the entire regenerated module and compared all 61 embedded proofs with their original sequents. The native exporter regression passed, and `Divstep/make.ml` returned all four rewritten target files. The [edition audit](handoff/audit_edition.py) checks the source ZIP against the pinned Git tree and verifies the archived source text, original sequent and independent reader receipt for every embedded position. [Download the migration edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-19256).

`handoff/index_outstanding.py --corpus hol-light-miz3-checked-corpus.zip` lists the saved original sequent, load context, diagnostic and available transcript members for each outstanding archived attempt. Pass `--selector` for a single source position and `--state "$STATE"` to verify the recorded producer and reader runtime modules against a restored checkpoint. `handoff/index_remaining_files.py --source hol-light-miz3-source-release.zip --corpus hol-light-miz3-checked-corpus.zip` joins those records with file coverage, whole-file receipts, entry profiles and upstream diagnostics. For each archived profile attempt it lists the available load markers, ordered shared needs, transcripts and worker exit receipts. Pass `--file` to inspect one original source or `--state "$STATE"` to include exact runtime verification. Pass `--spans` with the parser span table from the pinned original checkout to link retained literal calls to their binding selectors and archived checks by exact original byte range.

For files used by the HOL Light bootstrap, the file ledger includes the pinned source ranges of the relevant load directives. The toplevel, source loader, build utility, and two bignum adapters carry source-range evidence for their implementation roles.

For a corpus replay command listed in the ledger, `handoff/resume.py corpus-binding` takes the checked corpus ZIP, its `--run` path, and the original `--selector`. It checks the recorded source-load digests against the pinned checkout and restores the archived Miz3 modules. Add `--plan` to see the invocation before running HOL. Use `--archive` with a sealed corpus profile ZIP instead when working directly from a native checkpoint.

For an archived source window, the same command validates the original file and exact staged window digests. The replay uses the recorded byte range. The Apéry prefix attempts use this route.

For the three archived Apéry suffix attempts, supply `--suffix`, `--corpus`, and the saved `--selector` to `handoff/replay_apery_boundary.py`. It checks the complete original sequent after loading the suffix with the independently checked boundary certificate. [Exact suffix checks](handoff/evidence/apery-exact-suffix-sequents.json)

A run with a recorded `--through-binding` boundary also uses the original parser spans. The replay verifies every step of the recorded load route and reconstructs the exact prefix bytes before it runs HOL. It reads `work/spans.tsv` in the restored checkpoint by default. Supply `--spans` to point to a separate copy of the same parser inventory.

The group series attempted all 1,260 original binding positions. The [group inventory](handoff/evidence/group-inventory.json) records the five initial timeouts and their exact original sequent digests. The last of these, `SYLOW_THEOREM_COUNT_MOD`, now has a structured proof that cites its two independently checked local lemmas. The [Sylow receipt](handoff/evidence/sylow-eager.json) records the three proof digests, the exact source ranges, and the original loading context. The first ring source load stopped at `RING_SUM_SWAP`. A fresh producer and ordinary reader through that binding successfully checked a revised structured proof against the same full original sequent. The [ring source-load receipt](handoff/evidence/ring-sum-swap-inline.json) identifies the first edition that failed and the five native ring input archives that formed it.

The ring inventory now accounts for 2,049 independently checked proofs and 112 declarations across all 2,161 original positions. The complete candidate also places two checked local lemmas inside `EISENSTEIN_IRREDUCIBILITY_GEN`. The [Eisenstein receipt](handoff/evidence/eisenstein-eager.json) records the dependency order, original and rewritten source ranges, and the archive with all three original sequent digests. The proof text contains generated branch justifications. [Ring localization receipts](handoff/evidence/ring-localization.json) · [Ring timeout retries](handoff/evidence/ring-timeout-retries.json)

Reproduce the Eisenstein checks against the original prefix with the restored parser spans and the same ordered needs.

```bash
ring='@binding:Library/ringtheory.ml:28590:4:EISENSTEIN_IRREDUCIBILITY_GEN:0'
python3 "$STOCK/miz3/run_hol_miz3_batches.py" --root "$STOCK" \
  --out "$STATE/eisenstein-reproduction" --profile Library/ringtheory \
  --initial-need Library/binomial.ml --initial-need Library/pocklington.ml \
  --initial-need Library/card.ml --jobs 1 --seconds 600 --load-seconds 28800 \
  --spans "$STATE/batch-spans/Library-ringtheory.ml.tsv" --through-binding "$ring" \
  --binding "$ring" --local-site Library/ringtheory.ml:1290646 \
  --local-site Library/ringtheory.ml:1291043
```

Six core proof calls construct a theorem from a term supplied at runtime. The [core proof-generator evidence](handoff/evidence/core-proof-generators.json) records their pinned byte ranges and the ordinary HOL signatures of their enclosing functions. The [HOL probe](handoff/evidence/core-proof-generators.ml) reproduces the signature transcript.

The original ring loader also reports `MONOMIAL_RULE` as a function of type `term -> thm`. Its literal proof call uses the caller's term. The [ring generator receipt](handoff/evidence/ring-runtime-generator.json) records the source range, original signature transcript, and reproduction commands.

The restored group and ring runs can reuse a previous batch by original selector and sequent even when parser-reported expression grouping changes. New runs save the parser spans at the output root and with the first archive. The first Richter topology load failed in both ordinary roles immediately after `MAPPING_CONNECTED_ONTO_SEGMENT`. The [failure receipt](handoff/evidence/richter-from-topology.json) records the source digest, next binding, and diagnostic. Its complete preceding HOL phrases can be imported with the following command.

```bash
python3 "$STOCK/miz3/run_hol_miz3_batches.py" --root "$STOCK" \
  --out "$STATE/richter-prefix" --profile source/RichterHilbertAxiomGeometry/from_topology.ml \
  --initial-need Library/card.ml --initial-need Multivariate/determinants.ml \
  --initial-need RichterHilbertAxiomGeometry/Topology.ml --batch-size 48 --jobs 2 \
  --seconds 150 --load-seconds 28800 --spans "$STATE/work/spans.tsv" \
  --through-binding '@binding:RichterHilbertAxiomGeometry/from_topology.ml:10966:4:MAPPING_CONNECTED_ONTO_SEGMENT:0'
```

Use the same profile and ordered needs in a fresh output directory to reproduce the full-load diagnostic.

The [later Richter load diagnostics](handoff/evidence/richter-later-load-failures.json) identify the exact original bytes involved in the two further failures reached after repairing the first one. They include the ordinary HOL transcripts and the completion status of the 923-position original prefix run.

Ordinary HOL returned the full Richter article after three tactic compatibility edits. The [load receipt](handoff/evidence/richter-repaired-ordinary.json) identifies the successful source bytes and transcript. The [position-preserving repair](handoff/evidence/richter-source-compatibility.json) keeps the original quotations and records the exact source ranges. The following command imports the later bindings and reuses prefix proofs whose serialized sequents match.

```bash
python3 "$STOCK/miz3/run_hol_miz3_batches.py" --root "$STOCK" \
  --out "$STATE/richter-repaired" --profile source/RichterHilbertAxiomGeometry/from_topology.ml \
  --initial-need Library/card.ml --initial-need Multivariate/determinants.ml \
  --initial-need RichterHilbertAxiomGeometry/Topology.ml --batch-size 48 --jobs 3 \
  --seconds 180 --load-seconds 28800 \
  --compatibility-repairs "$TRANSFER/handoff/evidence/richter-source-compatibility.json" \
  --reuse-checked-from "$STATE/richter-prefix/archives"
```

The [Richter inventory](handoff/evidence/richter-inventory.json) records all 1,317 original positions, including 36 declarations. The resumed series reused all 894 checked prefix proofs and independently checked 384 further proofs, including all three repaired bindings. All three timeouts passed on retry, bringing the independent proof count to 1,281. The [retry receipts](handoff/evidence/richter-three-retries.json) link each result to its original sequent and the compatibility recipe.

## Original handoff edition

The checked release places **19,254 proofs in 334 of 677 original files**. Those files total 20.32 MB. The original byte ranges replaced total **8.94 MB of 54.61 MB**. Complete rewritten-file loads cover 268 files (10.89 MB). Of these, 170 files (4.66 MB) also cover every detected literal proof call. All sizes use decimal megabytes. The other files and original code remain available in the full tree.

[Full source ZIP](https://github.com/JUrban/hol-light-miz3/releases/download/miz3-checked-19254-60ea9041/hol-light-miz3-source-release.zip) · [Checked proof corpus](https://github.com/JUrban/hol-light-miz3/releases/download/miz3-checked-19254-60ea9041/hol-light-miz3-checked-corpus.zip) · [Per-file CSV](https://github.com/JUrban/hol-light-miz3/releases/download/miz3-checked-19254-60ea9041/hol-light-miz3-original-file-coverage-19254.csv)

## 1. Build a stock HOL Light with the exporter

The commands below use Linux, Bash, Git, GNU Make, a C toolchain, Python 3.10 or newer, and opam. The published checks on this machine used OCaml 4.14.1, Camlp5 8.02.01 and Zarith 1.14. The opam setup uses Camlp5 8.03.06 from the clean-build smoke test. The HOL pin's README covers platform packages. Work on a local filesystem with enough space for ordinary HOL logs and new proof archives.

```bash
git clone --depth 1 --branch miz3/machine-handoff https://github.com/JUrban/hol-light-miz3.git miz3-transfer
export TRANSFER="$PWD/miz3-transfer" STOCK="$PWD/hol-light-stock" STATE="$PWD/miz3-state"
git clone https://github.com/jrh13/hol-light.git "$STOCK"
git -C "$STOCK" checkout --detach 433477862bb90b328a593e012e09390e99b2439b

# On a machine with opam initialized, create this switch once.
opam switch create miz3-414 ocaml-base-compiler.4.14.1
eval "$(opam env --switch=miz3-414 --set-switch)"
opam install -y camlp5.8.03.06 zarith.1.14 ocamlfind ledit
export OCAML_TOPLEVEL_PATH="$(opam var lib)/toplevel"
python3 "$TRANSFER/handoff/resume.py" prepare --root "$STOCK"
make -C "$STOCK"
test -x "$STOCK/ocaml-hol"
python3 "$TRANSFER/handoff/resume.py" restore --state "$STATE"
```

`prepare` checks the Git revision and preserves local modifications. `restore` verifies each part against its SHA-256 and reads every ZIP member to verify its CRC. Rerunning it on an untouched restore verifies existing files. Keep new job results in separate directories except when explicitly resuming a batch series. The proof bodies, receipts, source offsets, historical toolchain modules and queue inputs travel with this Git branch as regular files. The complete published source ZIP and checked corpus are linked below.

In the persistent `/project` workspace, the stock checkout, restored checkpoint, local release downloads, and job logs are under `/project/.git/miz3-recovery`. Source that directory's `env.sh` before launching HOL jobs. It sets `TMPDIR` to `/project/.git/miz3-recovery/tmp` so intermediate files survive a workspace restart. Resume interrupted native batches from the sealed archives and their recorded runtime. The runner restores a compatible DMTCP dependency image when one is available.

Recover published whole-file checks from the last audited source ZIP when the original check directories are unavailable. The helper validates the published source digests and keeps each driver's recorded return status.

```bash
python3 "$TRANSFER/handoff/restore_source_receipts.py" \
  --source hol-light-miz3-source-release.zip --out "$STATE/published-checks"
```

## 2. Run the two-proof smoke test

```bash
python3 "$STOCK/miz3/run_hol_miz3_corpus.py" --root "$STOCK" \
  --out "$STATE/smoke" --profile 100/arithmetic --entry-bindings-only \
  --jobs 1 --profiles-at-once 1 --seconds 240 --load-seconds 3600 --defer-reader
python3 - "$STATE/smoke" <<'PY'
from pathlib import Path
from hashlib import md5
from zipfile import ZipFile
import sys
archive, = Path(sys.argv[1]).glob("archives/*.zip")
with ZipFile(archive) as z:
    inv = dict(row.split("\t") for row in z.read("inventory.tsv").decode().splitlines())
    disk = dict(row.split("\t") for row in z.read("disk.tsv").decode().splitlines())
    assert len(disk) == 2 and all(value == "checked" for value in disk.values())
    for selector in disk:
        key = md5(selector.encode()).hexdigest()
        assert md5(z.read("proofs/" + key + ".sequent")).hexdigest() == inv[selector]
    print(*disk, sep="\n")
PY
```

The two expected names are `ARITHMETIC_PROGRESSION_LEMMA` and `ARITHMETIC_PROGRESSION`. A producer pass writes the proof. A separate ordinary HOL reader reparses its saved text and compares the assumptions and conclusion with the original sequent.

## 3. Reproduce the group and ring batches

- The latest group source contains 1,207 independently checked proofs. Its original loader returned the entire rewritten file.
- The latest ring source contains 2,062 independently checked proofs. Its original loader returned the entire rewritten file.

```bash
python3 "$TRANSFER/handoff/resume.py" batch group --root "$STOCK" --state "$STATE" --plan
python3 "$TRANSFER/handoff/resume.py" batch ring  --root "$STOCK" --state "$STATE" --plan
```

Run each command again without `--plan`, in separate terminals. The helper restores the exact ML module bytes, validates saved original sequent digests, reuses the 48-position batch size and supplies the dependency loads in their original order. The new machine loads the article once in each ordinary role. It reuses sealed attempts whose positions and sequent digests match the current original inventory. A batch may contain a timeout or an unsupported proof. Use its `proofs/results.tsv` and `disk.tsv` to retry the affected selector separately.

Start with one proof worker per article. The recovery host caps HOL jobs to 20 CPUs and reserves room under 60 GB for simultaneous parents, producers, and independent readers. Use `resources.jsonl` under the recovery directory to account for each live job's measured peak PSS before admitting another large load. Each simultaneous command needs its own output directory. Keep the restored group and ring output paths for those two series.

## 4. Assign the remaining developments

| Work | Input and next check |
| --- | --- |
| Whole-tree coverage | `miz3-reference/original-file-coverage.csv` names all 677 original sources with original bytes, positions, literal calls and full-file status in the current edition. `miz3-reference/profiles.tsv` gives original profile outcomes and paths into the proof corpus. Some sources contain definitions or executable tactics without an eagerly produced theorem. |
| Multivariate topology | The original loader returned the current file with 2,448 embedded proofs. Use the outstanding sequent ledger and the ordered `initial_needs` in the restored `work/repair-wave-318-progressive-topology/request.json` for targeted retries. |
| Richter topology | The original loader returned the current file with 1,281 embedded proofs. Use the source and compatibility receipts above with `work/repair-wave-359-richter-topology-batches/plan.json` for targeted retries. |
| Paths and integration | Resume `paths-progressive` and `integration-progressive` from their sealed 48-position archives. Each archive records the ordered original needs and both exact reader runtimes. Use the latest sealed batches recorded in `handoff/checkpoint.json`. |
| Geometry, complex analysis and curves | Wave 315's `article-plan.json` maps articles to their shared first need. Fork after that original need to reuse the costly load while keeping articles isolated. Wave 275 records the elliptic-curve make-driver and its first sealed archive. Wave 289 contains the nested Taylor driver plan. Preserve driver order and inspect returned-file evidence. |
| Divstep | The published four files have 843 embedded positions, including 785 in `Divstep/hull_light.ml`. The original `Divstep/make.ml` returned the rewritten hull file after all 785 embedded proofs matched. |
| Formal inequalities | The original loaders returned all four trigonometric evaluation modules in wave 350. The published `arith_num.hl` includes the independently checked `DIV_BASE` and `ZERO_EQ_ZERO` from wave 362. Use the per-file ledger to select the remaining modules. |
| Hard failures and external tools | Use the profile’s saved producer and reader outcomes to reproduce its first failure. The restored `work/solver-sources/README.md` records SAT tool versions, patches and build instructions. Further prover-specific setup is in the import manual. Record an exact failing file, selector or driver, dependency, error and reproduction command for each remaining case. |

`Tutorial/all.ml` asks for a fresh HOL session at original lines 752 and 1318. The uninterrupted load reached the first `CORRECT_SEQ` and then failed when it attempted the shallow `Assign` definition in the deep-embedding context. The later temporal definitions also declare `False` and `True` before the functional programming example tries to use those names as constructors. The programming and geometry session reached `AXIOM_4` before its accumulated notation conflicted with `near_ring_axioms`.

Run through `@binding:Tutorial/all.ml:745:4:CORRECT_SEQ:0` with `--through-binding` and the pinned spans. Then run the byte ranges `27390 42979`, `49214 50236`, `50236 71207`, and `71207 77781` with `--source-window` in separate entry-only runs. Put PARI/GP on `PATH` for the Fermat examples. With PARI/GP, the original shallow session went on to fail at `CHEB_2N1` because `CHEB_2` and `CHEB_3` are unbound at line 1167. The standalone `Tutorial/Real_analysis.ml` uses explicit `CHEB_CONV` calls there. For the following range `43624 49214`, use `--source-window-context Tutorial/Real_analysis.ml --shared-first-need Library/analysis.ml --additional-shared-need Library/transc.ml --ordinary-shared-parent`.

Run the final range `77781 83342` with Maxima on `PATH` and add `--source-window-context Tutorial/Linking_external_tools.ml --shared-first-need Library/transc.ml --ordinary-shared-parent`. The standalone source declares the prerequisite used by this range. All ten proofs in the final range matched their original sequents. The runner retains the original byte offsets and records each session as a partial load of `Tutorial/all.ml`. The [solver receipt](handoff/evidence/tutorial-native-solvers.json) gives the package checksums and smoke inputs.

Use the same original byte ranges with `miz3/verify_miz3_sources.py --host "$STOCK" --source-window START STOP` when checking a rewritten candidate. Pass the original session prerequisites in order with `--load` before the final `--load Tutorial/all.ml`. The verifier translates the range through the proof correspondence and checks every embedded sequent in the rewritten session. `handoff/extend_edition.py --update-window FILE CANDIDATE RECEIPTS` requires a returned window for each embedded proof. The source ledger records those windows without counting an uninterrupted whole-file return.

The original worker scripts are included as historical recipes. Some contain absolute paths, resident-server coordination or memory gates from the old machine. The commands in this handoff use the portable public runners. Historical `.pid`, temporary fork state and elapsed OCaml sessions are unnecessary for a restart. Work that had only reached an in-memory intermediate state restarts from the preceding sealed batch.

On the recovery host, the DMTCP installation and process images are under `/project/.git/miz3-recovery/dmtcp`. Set `MIZ3_DMTCP_CACHE` to its `cache` directory and put `tool/bin` on `PATH` when rerunning with an explicit shared original dependency load. Each image contains an ordinary HOL context at a recorded loading stage. It can be restored across coordinator and worker restarts. The portable runner checks that the original revision, startup inputs, and ordered dependencies still match. The [importer manual](miz3/HOL_IMPORT.md) explains how to rebuild an image.

For an entry that starts in a fresh HOL session, use `--entry-bindings-only --ordinary-shared-parent` to fork both proof workers from a checkpoint of the core. The first core checkpoint on the recovery host took about 102 seconds to load and restored in 0.5 seconds.

The original real-analysis image in `dmtcp/realanalysis` took 2,568 seconds to load and 4.2 seconds to save. It restored in 2.7 seconds for the complete Lp-spaces file check. The determinant image in `dmtcp/cache/determinants-29504a294379d0f48fec` took 380 seconds to load and restored in 0.6 seconds for the WLOG example check. Each directory has a `checkpoint.json` with its exact context and image size. The images use the saved host paths and OCaml executable.

The Cauchy checkpoint includes `Library/binomial.ml`, `Library/iter.ml`, and `Multivariate/moretop.ml` in their original order. Its initial load took 2,519 seconds and its first restore took 2.61 seconds. The Degree dependency image includes the original homology and polytope files. It reached the restart handshake and then crashed before the source check. The earlier verified Metric image restored in 5.92 seconds. The checker loaded those two prerequisites in the same process and the rewritten Degree file returned with all 375 embedded sequents matched. The Jordan checkpoint stops immediately before the final article load in `Jordan/make.ml` and restored in 0.60 seconds.

The original bootstrap stage immediately before `define.ml` is in `dmtcp/derived/define-original-bootstrap-context`. Its initial load took 98.2 seconds. It restored in 1.81 seconds for the independent proof check and 0.50 seconds for the complete original-context `define.ml` check. The stage metadata records the exact original startup prefixes and the saved image size.

Two independent workers restored the same ring theory image in 6.72 and 1.00 seconds while both sessions stayed live. Each forked a reader that returned the same original `RING_SUM_SWAP` conclusion, and the second worker retained its session after the first exited.

Use the [CSDP package receipt](handoff/evidence/csdp-noble-packages.json) to reproduce the external solver for `Examples/sos.ml` on Ubuntu 24.04. The smoke problem checks that the solver loads and returns the expected objective. Use one proof worker per SOS producer because the original solver code uses a shared `param.csdp` within that producer’s scratch directory.

Use the same `handoff/resume.py batch` command with `paths`, `integration`, `realanalysis`, `measure`, or `transcendence` to resume the corresponding series. `--plan` checks the restored archives, source context and runtime digests before showing the invocation. Run without `--plan` to continue the native batches after restoring the old runtime from the checkpoint.

For a selected binding from a restored native batch, use `handoff/resume.py binding --root "$STOCK" --state "$STATE" --archive "$ARCHIVE" --selector "$SELECTOR" --out "$REPLAY"`. The command restores the recorded runtime, reapplies any recorded source prefix or compatibility edit, and checks that the original sequent matches the archive. Use `--plan` to see the invocation or `--spans` to supply a prefix's recorded offsets. The evidence ledger includes the command where both snapshots and the original batch archive are available.

To run independent articles after the same first dependency has loaded, use the named profiles in the saved plan, for example:

```bash
python3 "$STOCK/miz3/run_hol_miz3_corpus.py" --root "$STOCK" \
  --out "$STATE/geometry-cross" --profile 100/desargues --profile 100/pascal \
  --ordinary-shared-parent --shared-first-need Multivariate/cross.ml \
  --entry-bindings-only --profiles-at-once 2 --jobs 1 --seconds 240 --load-seconds 28800
```

Use `--through-binding` to export an original driver up to a complete source phrase. The producer and reader use the same pinned byte prefixes, and the archive records their digests separately from complete file inventories. This command checks the curve definitions and coordinate formulas before the concrete curve computations in `EC/make.ml`.

```bash
python3 "$STOCK/miz3/run_hol_miz3_corpus.py" --root "$STOCK" \
  --out "$STATE/ec-structural-driver-prefix" --profile EC/make \
  --ordinary-shared-parent --shared-first-need Library/pocklington.ml \
  --additional-shared-need Library/primitive.ml \
  --additional-shared-need Library/grouptheory.ml \
  --additional-shared-need Library/ringtheory.ml \
  --entry-bindings-only --include-binding-directory EC \
  --through-binding @binding:EC/computegroup.ml:72:4:ECGROUP_POW_CONV:0 \
  --spans "$STATE/work/spans.tsv" --profiles-at-once 1 --jobs 1 \
  --seconds 240 --load-seconds 28800
```

The standalone Cadical support loader reproduces the binding inventory in `native-085.zip`. Use `Cadical/make-test` for the upstream solver integration test.

```bash
python3 "$STOCK/miz3/run_hol_miz3_corpus.py" --root "$STOCK" \
  --out "$STATE/cadical-original-loader" --profile source/Cadical/make.ml \
  --entry-bindings-only --include-binding-directory Cadical \
  --ordinary-shared-parent --profiles-at-once 1 --jobs 1
```

The Jordan refinement retry in `native-090.zip` replays the final article from the byte-exact prefix of `Jordan/make.ml`. It snapshots `labels_flag` and `EVERY_STEP_TAC` at each theorem binding so later tactic changes do not affect earlier proofs. The independent reader starts from the same ordinary DMTCP stage and checks the saved proof text against the original HOL sequents.

```bash
python3 handoff/replay_jordan_refinements.py --root "$STOCK" \
  --archive "$STATE/jordan-refinement-state-replay/archives/27477434078ce5a7b715.zip" \
  --modules "$STATE/modules" --prefix "$STATE/jordan-driver/original-driver-prefix.ml" \
  --out "$STATE/jordan-refinement-reproduction"
```

Use the existing image's original prefix path to reuse that image. On the recovery host the saved prefix is `/project/.git/miz3-recovery/dmtcp/jordan-driver/original-driver-prefix.ml`. A fresh path can initialize a separate image from the same archived prefix and the pinned HOL checkout.

For a single outstanding Jordan proof, pass its original `--selector`. The command accepts retained driver prefixes for `misc_defs_and_lemmas.ml`, `metric_spaces.ml`, and `jordan_curve_theorem.ml`. It follows the archive's original tactic-state capture. Add `--plan` to verify its runtime module digests, driver prefix, original prerequisites, and original sequent before starting HOL. The file evidence ledger includes the replay command when it can verify these archived inputs.

If the producer exits after writing a proof's serialized original sequent, the evidence ledger records that binding and the process status. The proof remains outstanding until an independent reader matches it. The original source load and inventory remain available in the archived attempt.

To check the published Divstep source in place:

```bash
python3 "$STOCK/miz3/verify_miz3_sources.py" --host "$STOCK" --runtime "$STOCK" \
  --tree "$TRANSFER" --out "$STATE/divstep-source-check" --load Divstep/make.ml \
  --expect Divstep/divstep.ml --expect Divstep/idivstep.ml \
  --expect Divstep/hull_light.ml --expect Divstep/divstep_bounds.ml
```

## 5. Produce and publish the next source edition

1. Keep every sealed archive and each initial failure. A checked selector has saved proof text, its original full sequent and a separate successful reader receipt. A timeout may still have valuable producer output.
2. Use `miz3/build_miz3_sources.py` with `--root "$STOCK"`, a fresh `--out`, the restored `work/spans.tsv`, the published checked corpus and the new native corpus directories in that order. For a new local selector refresh `Miz3_source_spans.write` in the original context. Inspect every row in `miz3-reference/unplaced.tsv` and reconcile duplicate visits to the same source position.
3. Read rewritten files with `miz3/verify_miz3_sources.py` using their actual original loading driver. Retain `verification.json`, `embedded.tsv`, `returned-files.tsv` and the complete-file digest for the edition being published. Carry forward a complete-file receipt only when its digest still matches. Bootstrap core files have a different checking path, described in the import manual.
4. Use `miz3/package_hol_miz3_corpus.py` and `miz3/release_miz3_sources.py` for a checked corpus and full source release. The historical assembly recipes and file-check receipts are under the restored `work/` directory. The tag linked below is the byte-exact starting edition and preserves earlier checked compact renderings.

`handoff/extend_edition.py` assembles an update from a previously published source and corpus pair. Supply `--update FILE CANDIDATE RECEIPT` for each changed source. `CANDIDATE` is the output of `build_miz3_sources.py`. `RECEIPT` is the whole-file check directory for those exact bytes. Pass the new archive directories with `--native`, the pinned parser inputs with `--spans` and `--proof-calls`, and the restored checkpoint directory with `--state` to verify recorded runtime modules. The helper rebuilds and audits both ZIPs and emits the all-file CSV and evidence ledger.

For a receipt-only update, `--reuse-checked-corpus` carries forward the existing proof ZIP. It checks the updated files, their proof correspondence, and their original sequents against the previous edition. The source ZIP and evidence ledger are rebuilt and audited with the new receipts.

A source extension can reuse a native archive already present in the previous corpus. The packager compares the retained evidence byte for byte and keeps one copy. A changed receipt under the same run name requires a separate run name.

Run `python3 handoff/index_proof_typing.py --tree "$TRANSFER"` to review type-heavy Miz3 proof text across the rewritten tree, or pass `--source` with a published source ZIP. Add `--file Multivariate/topology.ml` to focus on one source, and repeat `--file` to include additional sources. The report lists each candidate's original selector, number of explicitly typed logical operators, and repeated type ascriptions. Some ascriptions fix otherwise ambiguous terms. The source packager emits the full report as `miz3-reference/proof-typing-candidates.tsv` and the edition audit checks it against the saved proof bodies.

Use `--format proofs` or `--format files` for total occurrences and distinct symbol counts. Use `--format proof-symbols`, `--format file-symbols`, or `--format symbols` for symbol frequencies. The counts cover parenthesized atom type ascriptions such as `(x:real)` and `((!) :(A->bool)->bool)` in the checked standalone proof text, including the theorem statement. Compound term ascriptions, type witnesses such as `(:N)`, `let x be real` declarations, comments, and quoted strings do not contribute. The edition audit recomputes the tables from the saved Miz3 bodies after matching them to the independently checked corpus.

Each source edition includes `miz3-reference/proof-typing-history.tsv` with per-file totals for successive proof snapshots. The snapshot digest covers the sorted source paths, original selectors, and proof digests. Source extensions carry the history forward. Pass `--typing-baseline OLD.zip` to `handoff/extend_edition.py` to add an earlier edition. Compare proof changes on the shared set of original selectors when the number of embedded proofs has grown.

Track how often published proofs require human corrections with `miz3-reference/proof-provenance-by-proof.tsv`, `proof-provenance-by-file.tsv`, and `proof-provenance-history.tsv`. The reports retain direct exporter receipts, earlier automated batch evidence, explicit hand edits, changed output, upstream Miz3, and unknown origins. The evidence ledger includes the per-file counts. When fixing a source proof, try the automated exporter in its original context first. Compare the number of automatically generated and hand-edited proofs over the same source selectors, together with the annotation count and whole-file check results.

When both editions include a provenance report, add `--with-provenance` to the baseline comparison. It prints each shared selector's recorded origin beside the before and after type counts. The comparison verifies the proof digests against the corresponding source bodies.
Add `--with-structure` to see which saved proofs gain or lose an explicit proof block. Review those changes alongside the typing and provenance totals.

```bash
python3 handoff/index_proof_typing.py --source "$CURRENT" \
  --file Multivariate/topology.ml --format proof-symbols
python3 handoff/index_proof_typing.py --source "$CURRENT" \
  --file Multivariate/topology.ml --baseline "$EARLIER" --with-provenance --with-structure
```

The [geometric algebra spans](handoff/evidence/geometric-algebra-local-spans.tsv) identify two eager local proofs in `define_pseudo_finite_type`. Append those rows to the pinned spans before building the Clifford and geometric algebra candidates from `$STATE/geometric-algebra`. Check both rewritten files through `Geometric_Algebra/geometricalgebra.ml` and pass their shared receipt to `--update` for both files.
5. Report the union of original ranges replaced, the count and original MB of files touched, and the count of whole rewritten files reloaded. Track readability separately. Some checked bodies retain `MIZ3_HOL_BRANCHES`. Inspect representative proofs after exporter changes. Publish revised code, coverage CSV, source ZIP, proof ZIP and SHA-256 digests together.

[Importer and checker manual](miz3/HOL_IMPORT.md) · [Complete-file ledger](miz3-reference/sources.tsv) · [Profile ledger](miz3-reference/profiles.tsv) · [Checkpoint inventory](handoff/checkpoint.json) · [Original file coverage](miz3-reference/original-file-coverage.csv)
