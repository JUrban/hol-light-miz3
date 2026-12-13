# HOL Light to Miz3 migration report

## Audited source edition 47,966

The exporter is usable for batch conversion of HOL Light developments whose original loading context can be reproduced. This edition places 47,966 independently checked proofs in 463 of the 677 original files. The rewritten files returned in their original loading contexts in 459 cases. The source bundle preserves all 677 original file paths, and its ledger records the evidence available for each. [Source ZIP](https://github.com/JUrban/hol-light-miz3/releases/download/miz3-migration-47966-exporter-evidence/hol-light-miz3-source-release.zip) · [Release and downloads](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47966-exporter-evidence) · [Audit manifest](migration-47966-exporter-evidence.json) · [Strict original-source audit](evidence/strict-original-sequent-inventory-audit.json) · [Importer manual](../miz3/HOL_IMPORT.md)

The edition covers 41,366 of 41,537 detected literal proof calls (99.6%). The ledger classifies the 17 parser diagnostics as 16 OCaml grammar extensions and one Miz3 theorem template. Of the 171 detected calls still uncovered, 16 are in `Examples/apery.ml`. Group theory has whole-file evidence and coverage of all 1,183 detected calls. Ring theory has whole-file evidence and coverage of 2,064 of 2,065 detected calls, with one retained call inside `MONOMIAL_RULE`. The file ledger records original source ranges, available diagnostics, and replay commands where archived inputs support them. [Coverage CSV](https://github.com/JUrban/hol-light-miz3/releases/download/miz3-migration-47966-exporter-evidence/hol-light-miz3-original-file-coverage-47966.csv) · [File evidence ledger](https://github.com/JUrban/hol-light-miz3/releases/download/miz3-migration-47966-exporter-evidence/hol-light-miz3-file-evidence-47966.jsonl.gz)

The ledger links 164 remaining calls to a verified runtime generator or to a proof or attempt at the exact call range. An independently reproduced original load failure precedes 7 other calls. Every retained call has a linked record.

## How much worked automatically

| Origin of the saved proof text | Proofs |
| --- | ---: |
| Automatic export with a direct proof and sequent receipt | 10,441 |
| Automatic export supported by the archived batch record | 31,617 |
| Explicitly recorded hand edit | 13 |
| Upstream Miz3 | 210 |
| Changed after an exporter receipt | 0 |
| Origin unclassified | 5,685 |
| **Total** | **47,966** |

The archive verifies automatic generation of 42,058 published proofs (87.7%). Of these, 41,648 have no archived source-compatibility flag. The audit established provenance for 8,626 previously unclassified proofs by matching the published proof and full HOL sequent to 83 saved producer runs. The overall human correction rate is undetermined because 5,685 published proof origins are unclassified. The 13 recorded hand edits give a confirmed minimum. The archived source-compatibility flag applies to 410 proofs. It includes 2 scripted tactics that replayed unchanged original prefixes. The other 408 have recorded context repairs. [Archive match audit](evidence/provenance-confirmation-45489.json) · [Per-proof provenance](https://github.com/JUrban/hol-light-miz3/blob/miz3-migration-47966-exporter-evidence/miz3-reference/proof-provenance-by-proof.tsv) · [Provenance by file](https://github.com/JUrban/hol-light-miz3/blob/miz3-migration-47966-exporter-evidence/miz3-reference/proof-provenance-by-file.tsv) · [Provenance history](https://github.com/JUrban/hol-light-miz3/blob/miz3-migration-47966-exporter-evidence/miz3-reference/proof-provenance-history.tsv)

In one complete Probability batch, all 561 proof targets passed directly from the exporter without hand edits or source repairs. This covers 479 proofs in `expectation.ml` and 82 in `martingales.ml`. A separate load of the original driver prefix returned with all 561 rewritten sequents matching. The run also checked 57 declarations, which stay as original HOL code. [Probability release](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-44609) · [Per-proof receipts](https://github.com/JUrban/hol-light-miz3/blob/miz3-migration-44609/miz3-reference/proof-provenance-by-proof.tsv)

The source download contains the exact importer sources that passed its native regression. Its four OCaml export and rendering modules contain 2,891 physical lines, including blank lines and comments. The count covers `miz3_of_hol.ml`, `miz3_of_hol_input.ml`, `miz3_readable.ml`, and `miz3_readable_list.ml`. [Bundled importer receipt](https://github.com/JUrban/hol-light-miz3/blob/miz3-migration-47966-exporter-evidence/miz3-reference/importer-runtime.json)

The first fixed-target comparison used five original proof positions in `Library/calc_real.ml`. The previous observer found three and the batch stopped because it could not find two proofs inside rewrite-rule lists. With the new partial-batch handling, the same observer exported the three it found and recorded the two missing targets. The revised observer found and exported all five. Every exported proof in those two runs passed independent checking and a complete rewritten-file load without hand edits. [Comparison results](evidence/calc-real-export-comparison.json) · [Initial archives](checkpoint/native-111.zip) · [Partial-batch archive](checkpoint/native-112.zip)

A second comparison used the same 31 applications of a local proof function in `Jordan/tactics_ext2.ml`, from the same original driver prefix. The earlier exporter observed zero. The revised exporter observed and converted all 31 without hand edits, and each passed independent checking and the complete rewritten-file load. The scoring script includes missing or failed targets in the denominator and records typing counts on the exact checked text. These two comparisons target specific exporter changes. A broader benchmark remains to be run. [Jordan comparison](evidence/jordan-local-prover-export-comparison.json) · [Tested local-prover revision](https://github.com/JUrban/hol-light-miz3/tree/1bad8fc30c8a0ebfa4bec68be963891e5c502d92/miz3) · [Scoring script](score_export_runs.py)

A fixed check requested a valid `Library/isum.ml` proof offset and the adjacent byte. The earlier runner stopped before independent checking. The updated runner exported and independently checked the proof at the valid offset and recorded the adjacent byte as missing. [Local proof batch comparison](evidence/taylor-theorem-expression-and-local-batch-replay.json)

In `Library/card.ml`, 283 of the 286 published proofs now have direct automatic exporter receipts. All 286 proof origins were previously unclassified. The proof annotation count fell from 62,204 to 8,969, and the original source replay matched all 286 rewritten sequents. The Metric recheck matched all 2,462 rewritten sequents, including eight automatic proofs recovered from earlier timeouts. [Metric and Cardinality replays](evidence/metric-and-card-original-replays.json)

All 810 Words re-exports passed the independent check and gave direct provenance for previously unclassified proofs. The original source recheck matched all 858 sequents. The file went from 84,111 explicit annotations to 3,978. All 18 Morley theorems now have checked Miz3 proofs and a complete replay receipt. The Gamma replay matched all 84 sequents, including six new initializer proofs. The original inequalities driver matched 20 float-power and 62 natural-arithmetic sequents, including five new initializer proofs. [Words, Morley, and Gamma replays](evidence/words-morley-and-gamma-replays.json)

All 654 saved sequents matched in the complete original replays of Integer, Products, Permutations, and Wellordering. The edition installed 654 direct automatic exports in those files and reduced the explicit annotation count from 118,215 to 1,587. In 120 sequents the new original run assigned different numbers to generated type variables. The audit verifies the renumbering and retains both byte representations. [Library replay records](evidence/library-original-sequent-renumbering.json)

The original Vectors load returned with all 1,166 sequents matched. Direct automatic receipts identify 1,166 saved Vectors proofs and the explicit type annotation count fell from 128,843 to 3,311. The Wilf-Zeilberger replay matched all 71 sequents, including three newly recovered proofs. [Vectors and Wilf-Zeilberger replays](evidence/vectors-and-wz-replays.json)

In `Rqe/work_thms.ml`, 126 of 135 selected proofs were re-exported automatically. The complete original driver replay matched all 145 rewritten sequents. The upstream `run_script` retained call also has a compiler receipt from the original Miz3 checker and source. [Replay evidence](evidence/rqe-original-automation-and-miz3-generator.json)

`GL/gl.ml` supplied 140 automatic re-exports. All 140 sequents matched in the original driver replay. Explicit type annotations fell from 8,510 to 215. `Library/matroids.ml` supplied 155 automatic re-exports. All 156 sequents matched in the original driver replay. Explicit type annotations fell from 18,827 to 481. [Replay evidence](evidence/gl-and-matroids-original-automation.json)

The Wilf–Zeilberger exporter now saves explicit recurrence certificates for all 42 examples. Maxima discovers the certificate during export and the native HOL rule reconstructs the saved proof. The independent Miz3 reader and the complete original WZ driver matched all 42 original sequents. [Replay evidence](evidence/wz-explicit-certificate-original-driver.json)

Six trigonometric proofs passed independent checking at their original call positions. The original Formal Inequalities driver returned all three rewritten articles with 55 sequents matched. [Replay evidence](evidence/formal-trig-original-verifier-driver-whole-articles.json)

Six proofs passed to tactics in `Jordan/metric_spaces.ml` were exported automatically and passed the independent Miz3 reader. The original Jordan loader returned with all 213 rewritten sequents matched. [Replay evidence](evidence/jordan-original-metric-spaces-eager-tactic-arguments.json)

Five further tactic-argument proofs passed independent checking in Jordan and Geometric Algebra. Both original loaders returned after all 305 sequents matched. The archive also records the exact Geometric Algebra call whose export failed its check. [Replay evidence](evidence/jordan-and-geometric-algebra-original-eager-tactic-arguments.json)

A proof in `Geometric_Algebra/geometricalgebra.ml` passed independent checking when exported at its original source prefix. The complete original loader then returned with all 220 rewritten sequents matched. [Replay evidence](evidence/geometric-algebra-prefix-proof-original-full-file.json)

`Multivariate/degree.ml` returned in its original loader with 381 sequents matched. The independent reader passed 6 newly exported local proofs. [Replay evidence](evidence/degree-original-exact-local-call-replays.json)

`EC/edwards.ml` returned in its original loader with 21 sequents matched. The independent reader passed 1 newly exported local proofs. [Replay evidence](evidence/edwards-original-tactic-argument-and-exact-call-ledger.json)

All 243 GL and Ssrbool proofs were automatically re-exported and passed the independent reader. Both original articles returned with every selected sequent matched. Four Measure refinements reduced explicit typing from 90,741 occurrences to 1,601. The original Measure loader returned with all 756 selected sequents matching. [Replay evidence](evidence/gl-ssrbool-and-measure-original-refinements.json)

The original Montgomery loader returned with all 16 sequents matched, including its newly exported tactic argument. The original Ssrnat article returned with all 294 sequents matched. The edition selects 293 automatic re-exports whose explicit typing fell from 6,792 occurrences to 11. The shorter earlier text is retained for one alias. [Replay evidence](evidence/montgomery-and-ssrnat-original-replays.json)

`100/pnt.ml` returned in its original loader with 77 sequents matched. The independent reader passed 3 newly exported local proofs. [Replay evidence](evidence/pnt-original-exact-local-call-replays.json)

Earlier automatic runs establish the origin of 51 unchanged proof texts. Each match includes the same selector, the complete checked HOL sequent, and the same proof bytes. [Archive comparison](evidence/archive-matched-proof-origins-47564.json)

The original Measure loader returned with all 767 chosen sequents matched, including eleven additional local proofs and the four checked readability refinements. [Replay evidence](evidence/measure-and-exact-call-original-replays.json)

14 exact local proofs passed independent checking. The original loaders for the 4 rewritten files returned after matching all 3,526 sequents. [Replay evidence](evidence/geometry-and-misiurewicz-original-exact-local-calls.json)

Three automatic Sigma completeness re-exports reduced explicit type annotations from 24,929 to zero. The original Arithmetic driver returned with all 52 rewritten sequents matching. [Native replay evidence](evidence/original-sigmacomplete-typing.json)

4 exact local proofs passed independent checking. The original loaders for the 3 rewritten files returned after matching all 769 sequents. [Replay evidence](evidence/nested-analysis-original-exact-local-calls.json)

The observer now recovers eager local proofs that use closed compositions of standard HOL tactics. The three previously unobserved integer division proofs passed independent checking with zero explicit symbol type annotations. The original integer bootstrap matched all 500 rewritten sequents. [Native comparison](evidence/int-bootstrap-composed-tactic-proofs.json)

A direct compiler probe tied the remaining ring-theory generator to its exact source range. The full original Rqe examples load reached its two-hour budget. Its converted proof has an original-context source-window receipt. [Native evidence](evidence/int-bootstrap-composed-tactic-proofs.json)

Seven ranked Paths proofs were automatically re-exported and independently checked. Their explicit symbol type ascriptions fell from 78,639 to 124. All 1,058 sequents matched in the original file replay. [Paths replay evidence](evidence/paths-original-ranked-typing.json)

A shared original core checkpoint supported automatic re-export of all 215 Reflexive, Symmetric and Transitive Closure and Integer Sums proofs. The original loaders matched every sequent. The new receipts establish automatic provenance for all 215 positions, including 23 byte-identical copies. [Native comparison](evidence/rstc-and-isum-exporter-provenance.json)

The original Integration loader matched all 892 rewritten sequents, including seven new local proofs. The remaining selected local proof has an archived 360-second timeout at its exact source range. The Arithmetic driver matched all 54 rewritten sequents. The exporter now preserves the local definition citation and the composed conversion used to prove `AXIOM_THM`. [Native replay evidence](evidence/integration-and-lexical-arithmetic-original-replays.json)

The original float-data test returned with all three theorem components after enabling its stock floating-point log option. The first complete theorem sequent matched the default run before its log-directory rename diagnostic. [Native replay](evidence/formal-float-data-original-logging-replay.json)

The original Flyspeck loader matched all 285 rewritten sequents, including two new local proofs. Fresh automatic receipts identify 114 previously unclassified proofs. The file ledger now links all three Formal Inequalities source runs to their replay scripts and full returned theorem sequents. [Replay evidence](evidence/flyspeck-cooper-and-computed-example-evidence.json)

A newly checked local proof in Pick’s theorem closes the retained call at its original source position. The complete original article matched all 41 rewritten sequents. The original analysis replay matched all 483 rewritten sequents and identified 87 automatic exports. [Replay evidence](evidence/pick-and-ready-original-context-replays.json)

The Divstep lattice proof now exports through the original lexical binding and independently matches its complete original sequent. The original Divstep driver returned with all 796 rewritten sequents matching. [Replay evidence](evidence/divstep-original-forwarded-lattice-proof.json)

The original Measure loader matched all 767 rewritten sequents. Five large proofs retain their declarative blocks and go from 72,152 explicit type ascriptions to 1,602. [Replay evidence](evidence/measure-declarative-typing-refinements.json)

The original HOL88, Transcendence, Metric, and Flyspeck loaders matched all 3,143 rewritten sequents. Fresh receipts establish automatic provenance at 547 positions. The automatic Flyspeck retry embeds `CONV0_INJECTIVE_LINEAR_IMAGE` using its original HOL tactic. [Replay evidence](evidence/hol88-transcendence-and-metric-automatic-origins-and-flyspeck.json)

The two Euler–Maclaurin local proofs passed independent checks at their exact original byte ranges. The original Realanalysis file returned with all 1,353 rewritten sequents matching. The original Msum loader matched all 83 sequents, and 77 positions gained automatic export receipts. [Replay evidence](evidence/realanalysis-exact-euler-proofs.json)

Three retained calls now have checked Miz3 proofs. The original-tactic retry recovered `AZIM_EXISTS` and `COS_AZIM_DIHV` in Flyspeck after the trace had timed out. The original Tutorial context returned after checking `KOCHEN_SPECKER_LEMMA`. Both complete files matched all 292 embedded sequents. [Replay evidence](evidence/retained-flyspeck-and-tutorial-proofs.json)

The original Logic and Divstep drivers matched all 1,483 rewritten sequents. Fresh receipts establish automatic provenance for 712 previously unclassified proofs. Across the 699 proof texts that changed, explicit type annotations fell from 421,009 to 2,290. [Replay evidence](evidence/logic-and-divstep-original-automatic-origins.json)

The next original Flyspeck replay checked 5 recovered positions and matched all 293 rewritten sequents. [Replay evidence](evidence/flyspeck-retained-tactic-archive-recheck.json)

The observed `Rqe/examples.ml` replay reached its 7,200-second load budget. The last observed theorem came from the expression at line 461. A separate stock-source run from the original Rqe driver reached its 120-second budget with the observer absent. The portable source-window replay matched the complete sequent of the theorem at line 1387. The file ledger links both archived load transcripts and records the exact HOL commands. [File evidence ledger](https://github.com/JUrban/hol-light-miz3/releases/download/miz3-migration-47966-exporter-evidence/hol-light-miz3-file-evidence-47966.jsonl.gz) · [Portable replay command](../HANDOFF.md#migration-checkpoint)

The original-tactic retry supplied 3 more automatic proofs in `100/dirichlet.ml`. The full original article replays matched 70 sequents. [Replay evidence](evidence/retained-original-tactics-dirichlet.json)

The original-tactic retry supplied 16 more automatic proofs in `Multivariate/gamma.ml`, `100/pick.ml`, `100/pnt.ml`. The full original article replays matched 226 sequents. [Replay evidence](evidence/retained-original-tactics-gamma-pick-pnt.json)

Source assembly retained the checked local lemma in `EDWARDS_ADD_ASSOC` and placed the archived outer proof at the remaining tactic. The original Edwards article returned with all 22 sequents matching. [Replay evidence](evidence/ec-edwards-archived-outer-and-local.json)

A lexer that reads quoted tactics with constant stack space recovered `LOGZETA_EXISTS` and `NEARNEWMAN_EXISTS`. Both earlier workers reached the parser and exited during lexing, including in the 128 MiB stack control. The independent reader accepted both proofs and the original PNT article matched all 87 rewritten sequents. [Replay evidence](evidence/pnt-quoted-tactic-lexer-recoveries.json)

A fresh replay of the archived Jordan candidate from a relocated directory reproduced all 36 embedding rejections and matched 671 other sequents. The candidate kept the original HOL proof at each rejected position. [Replay transcript and receipt](evidence/jordan-relocated-source-check.json)

The original-tactic retry supplied 4 more automatic proofs in `Multivariate/gamma.ml`, `100/pnt.ml`. The full original article replays matched 189 sequents. [Replay evidence](evidence/retained-original-tactics-after-lexer-fix-gamma-pnt.json)

The original-tactic retry supplied 2 more automatic proofs in `100/green.ml`. The full original article replays matched 112 sequents. [Replay evidence](evidence/retained-original-tactics-after-lexer-fix-green.json)

A complete pass over the 114 unclassified Pi-series and Four Squares proof positions returned 114 independent checks. The source edition used 110 of those automatic exports and reduced their explicit type annotations from 59,744 to 1,868. The original articles matched all 122 rewritten sequents. [Replay evidence](evidence/piseries-and-four-squares-original-automatic-origins.json)

The original-tactic retry supplied 4 more automatic proofs in `Multivariate/convex.ml`. The full original article replays matched 925 sequents. [Replay evidence](evidence/retained-original-tactics-after-lexer-fix-convex.json)

The original-tactic retry supplied 1 more automatic proofs in `100/pick.ml`. The full original article replays matched 44 sequents. [Replay evidence](evidence/retained-original-tactics-after-lexer-fix-pick.json)

The original-tactic retry supplied 5 more automatic proofs in `100/isoperimetric.ml`. The full original article replays matched 12 sequents. [Replay evidence](evidence/retained-original-tactics-after-lexer-fix-isoperimetric.json)

The original-tactic retry supplied 4 more automatic proofs in `Multivariate/cauchy.ml`. The full original article replays matched 480 sequents. [Replay evidence](evidence/retained-original-tactics-after-lexer-fix-cauchy.json)

Six retained Fifteen Theorem proofs passed independent checks in two original source prefixes. The archived evidence includes each complete original sequent, the ordered dependencies, and the exact source prefix digest. [Prefix replay evidence](evidence/fifteen-original-retained-prefix-proofs.json)

A shared checkpoint of the original Realanalysis context supported 125 automatic re-exports in `Multivariate/geom.ml`, `Multivariate/lpspaces.ml`. The original loaders matched all 163 rewritten sequents. [Replay evidence](evidence/realanalysis-descendants-exact-automatic-origins-qualified-loader.json)

The original-tactic retry supplied 6 more automatic proofs in `Multivariate/paths.ml`. The full original article replays matched 1,064 sequents. [Replay evidence](evidence/retained-original-tactics-after-lexer-fix-paths.json)

The original Jordan Float article supplied 94 automatic re-exports. The original Jordan loader matched all 97 rewritten sequents. [Replay evidence](evidence/jordan-float-original-automatic-origins-from-core.json)

The original-tactic retry supplied 5 more automatic proofs in `Examples/misiurewicz.ml`. The full original article replays matched 18 sequents. [Replay evidence](evidence/retained-original-tactics-current-lexer-misiurewicz.json)

4 finite-base proofs passed independent checks from one saved original Fifteen Theorem prefix. [Finite-base proof receipts](evidence/fifteen-cross124-early-finite-base-checks.json)

The original-tactic retry supplied 2 more automatic proofs in `Multivariate/topology.ml`. The full original article replays matched 2,450 sequents. [Replay evidence](evidence/retained-original-tactics-current-lexer-topology.json)

The original Three Squares loader matched all 89 rewritten sequents, including the recovered proof of `TSQ_DISC1`. The original Formal Inequalities driver matched 33 verifier sequents, including 12 automatic recoveries. [Replay evidence](evidence/verifier-and-three-squares-original-replays.json)

Six Exp and Log proofs matched independent checks and all 16 rewritten sequents matched the original Formal Inequalities driver. Four Geometric Algebra basis proofs passed independent checks and all 224 rewritten sequents matched in the original file. [Replay evidence](evidence/formal-exp-log-and-geometric-basis-replays.json)

Six freshly generated declarative verifier proofs passed independent checks after closing their transformed hypotheses. The original driver matched all 39 rewritten sequents. [Replay evidence](evidence/formal-verifier-composition-tracked-runtime.json)

The original Functionspaces driver matched all 408 rewritten sequents after placing 98 independently checked wrapper and conjunction proofs. [Replay evidence](evidence/functionspaces-recovered-wrapper-original-driver.json)

`Multivariate/clifford.ml` recovered 32 automatic proofs from the original expressions. The original file replay matched all 96 rewritten sequents. [Replay evidence](evidence/multivariate-clifford-original-prerequisites-current-rule-compositions-saved-context.json)

The original Model driver matched all 127 rewritten sequents after placing 112 independent automatic exports. The selected proofs went from 55,299 explicit type annotations to 1,791. [Replay evidence](evidence/model-exact-original-driver-automatic-origins.json)

The shared original Fifteen Theorem prefix supported 12 of 12 independent finite-base proof checks. [Complete independent receipt](evidence/fifteen-cross124-complete-finite-base-checks.json)

The original Formal Inequalities driver matched all 74 Taylor arithmetic sequents. [Replay evidence](evidence/formal-taylor-arithmetic-original-private-module.json)

4 Functionspaces proofs passed independent checks at the original tactic state. The original driver matched all 412 rewritten sequents. [Replay evidence](evidence/functionspaces-final-aligned-type-prefixes.json)

A qualified conversion and a composed reflexivity rule both passed independent checking in Taylor arithmetic. The original driver matched all 76 rewritten sequents. [Replay evidence](evidence/formal-taylor-arithmetic-final-qualified-rules.json)

Three additional Geometric Algebra proofs passed exact independent checks at their original source prefixes. Each original range contains a checked local proof placement. The archive records the nested ranges for a combined rewrite. [Replay evidence](evidence/geometric-algebra-final-exact-tactic-prefixes.json)

`100/pascal.ml` recovered 1 automatic proofs from the original expressions. The original file replay matched all 45 rewritten sequents. [Replay evidence](evidence/100-pascal-original-prerequisites-retained-tactics-current-runtime.json)

All 73 selected Ramsey proofs were re-exported automatically. The edition records direct automatic provenance for 37 proofs. The complete original article matched all 96 sequents, and the number of explicit type annotations fell from 5,954 to 421. [Replay evidence](evidence/100-ramsey-original-prerequisites-fresh-automatic-origins.json)

`100/platonic.ml` recovered 1 automatic proofs from the original expressions. The original file replay matched all 71 rewritten sequents. [Replay evidence](evidence/100-platonic-original-prerequisites-retained-tactics-current-runtime.json)

The Bertrand run independently checked 86 of 87 selected automatic re-exports, with one timeout. The edition records direct automatic provenance for 63 proofs. The complete original article matched all 87 sequents, and the number of explicit type annotations fell from 32,697 to 1,419. [Replay evidence](evidence/100-bertrand-original-prerequisites-fresh-automatic-origins-with-pari.json)

Ten high-annotation Topology proofs were re-exported automatically, reducing their explicit annotations from 9,802 to 160. The complete original article matched all 2,450 sequents. The original elliptic curve contexts matched all 14 Edwards25519 and 17 Montgomery sequents. The three archived Hashek proofs independently matched the original bootstrap theorem values. [Replay evidence](evidence/combined-verified-native-source-replays.json)

The complete rewritten `Rqe/examples.ml` invocation reached a 14,400-second load budget. Its last returned theorem was the quintic example at original line 461. The next original example, the sextic at line 485, has the same source bytes in the rewritten file and independently reached a 180-second budget from the saved original Rqe driver. The converted theorem has an original source-window receipt. [File evidence ledger](https://github.com/JUrban/hol-light-miz3/releases/download/miz3-migration-47966-exporter-evidence/hol-light-miz3-file-evidence-47966.jsonl.gz)

The Fifteen Theorem checkpoint holds the native source state after 926 exact original sequent matches. An isolated restart restored both HOL processes and checked the saved prefix receipt in 16.62 seconds while the primary source replay continued. Later checkpoints preserve 941, 950, 953, and 971 exact matches. Their isolated restores took 17.16, 14.61, 18.22, and 22.85 seconds, respectively. [Verified checkpoint](evidence/fifteen-original-verified-prefix-checkpoint.json)

One complete Fifteen Theorem replay placed 16 additional automatic proofs and 3 declarative reprints. All 979 rewritten sequents matched the original article. The three reprints reduced their combined type annotations from 5,316 to zero. [Replay evidence](evidence/fifteen-theorem-combined-retained-finite-base-budgets.json)

## Readability and the reported examples

This edition has 3,447,111 explicit type ascriptions across 2,934 distinct printed symbol names. 17,088 proofs have zero and 30,878 have at least one. The tables count every parenthesized type ascription on an individual atom in the saved Miz3 text, including the theorem statement. Repeated annotations count each time they appear. [Counts by proof](https://github.com/JUrban/hol-light-miz3/blob/miz3-migration-47966-exporter-evidence/miz3-reference/proof-typing-by-proof.tsv) · [Counts by file](https://github.com/JUrban/hol-light-miz3/blob/miz3-migration-47966-exporter-evidence/miz3-reference/proof-typing-by-file.tsv) · [Symbol frequencies](https://github.com/JUrban/hol-light-miz3/blob/miz3-migration-47966-exporter-evidence/miz3-reference/proof-typing-symbols.tsv) · [Counts by proof and symbol](https://github.com/JUrban/hol-light-miz3/blob/miz3-migration-47966-exporter-evidence/miz3-reference/proof-typing-symbols-by-proof.tsv) · [Counts by file and symbol](https://github.com/JUrban/hol-light-miz3/blob/miz3-migration-47966-exporter-evidence/miz3-reference/proof-typing-symbols-by-file.tsv) · [Typing history](https://github.com/JUrban/hol-light-miz3/blob/miz3-migration-47966-exporter-evidence/miz3-reference/proof-typing-history.tsv)

All 78 floating-point proofs in `IEEE/float_thms.hl` now have automatic receipts. The original IEEE driver returned with all 78 rewritten sequents matching, and the total explicit symbol type annotations fell from 89,892 to 4. [Complete IEEE floating-point replay](evidence/inverse-function-and-original-analysis-ieee-replays.json)


Five proofs in `IEEE/float_thms.hl` went from 47,775 explicit symbol type annotations to zero. The reprints passed independent checking, and the original IEEE driver returned with all 78 rewritten sequents matching. [IEEE native replay](evidence/ieee-float_thms-ranked-typing-original-driver.json)


Three Integration proofs kept their declarative blocks and reduced explicit annotations from 31,587 to 232. The original Integration file matched all 892 rewritten sequents. The IEEE fixed-point article matched all 84 rewritten sequents and includes 79 shorter automatic proof texts. [Integration and IEEE original replays](evidence/integration-measure-ieee-and-projective-replays.json)


Six automatic Metric proof reprints reduced explicit type annotations from 56,829 to 399. All six passed independent checking. The complete original loader matched 2,464 rewritten sequents. [Replay evidence](evidence/metric-ranked-archived-compaction.json)

Four automatic Measure proof reprints reduced explicit type annotations from 61,670 to 2,426. All four passed independent checking. The complete original loader matched 767 rewritten sequents. [Replay evidence](evidence/measure-ranked-archived-compaction.json)

Sixteen automatic Group and Ring proof reprints reduced explicit type annotations from 79,941 to 312. All sixteen passed independent checking. The two complete original loaders matched 3,269 rewritten sequents. [Replay evidence](evidence/algebra-ranked-archived-compaction.json)

The automatically reprinted `EDWARDS_ADD_ASSOC` proof went from 14,753 explicit type annotations to 253. It passed independent checking, and the original Edwards loader matched all 22 rewritten sequents with the current checker. A separate restored reader exited inside native allocation after a forced heap compaction. The complete loader returned in the replay without that forced collection. [Replay evidence](evidence/ec-edwards-compact-archived-proof.json)

Eight heavily annotated Topology proof texts were automatically reprinted with the same declarative steps. Their explicit type annotations fell from 9,768 to 79. All eight passed the independent reader, and the original Topology loader matched all 2,448 rewritten sequents. [Replay evidence](evidence/topology-ranked-archived-compaction.json)

Four automatic Pick exports kept their declarative structure and reduced explicit type annotations from 14,700 to 62. The original article recheck matched all 41 sequents. [Replay evidence](evidence/pick-original-structured-typing.json)

Four automatic Pi-series exports kept their declarative structure and reduced explicit type annotations from 26,490 to zero. The original article recheck matched all 85 sequents. [Replay evidence](evidence/piseries-original-structured-typing.json)

The latest 133 automatic re-exports preserve existing declarative blocks and reduce explicit type ascriptions from 154,545 to 644. All 2,882 sequents matched across the complete original replays. The Complex Numbers file now has fresh automatic receipts for 112 previously unclassified proofs. The published Topology homeomorphism proof retains its declarative steps and one type ascription. The Analysis pass restored declarative blocks to 26 automatic proofs. All 483 rewritten sequents matched in its original loader. [Replay evidence](evidence/structured-proof-typing-refinements.json)

On the same 2,443 proof selectors in `Multivariate/topology.ml`, the number of explicitly typed symbol occurrences fell from 178,300 to 104,847, a 41.2% reduction. The audited snapshots record fewer occurrences in 29 proofs. `HOMEOMORPHIC_MAPS_EUCLIDEAN_SPACE_EUCLIDEAN_GEN` went from 31 to 1, for `basis`, through a recorded hand edit. The count covers parenthesized type ascriptions on individual symbols in saved Miz3 text, including the theorem statement. The counts also flag newer outliers such as `KRONECKER_RESCALED` and `ABSOLUTELY_CONTINUOUS_RESTRICT`, with 703 and 645 occurrences respectively. The symbol `from` has explicit type annotations in 274 proof bodies across 27 files. A compact printer change for this keyword passed the native regression. The two Probability proofs went from 645 type ascriptions to one and from 703 to seven, respectively. All 339 sequents matched during the complete `martingale_convergence.ml` replay. [Earlier Topology snapshot](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-36732-topology-count-ranked) · [Rewritten theorem](https://github.com/JUrban/hol-light-miz3/blob/miz3-migration-47966-exporter-evidence/Multivariate/topology.ml#L2011) · [Counts by file](https://github.com/JUrban/hol-light-miz3/blob/miz3-migration-47966-exporter-evidence/miz3-reference/proof-typing-by-file.tsv) · [Counts by proof](https://github.com/JUrban/hol-light-miz3/blob/miz3-migration-47966-exporter-evidence/miz3-reference/proof-typing-by-proof.tsv) · [Counts by proof and symbol](https://github.com/JUrban/hol-light-miz3/blob/miz3-migration-47966-exporter-evidence/miz3-reference/proof-typing-symbols-by-proof.tsv) · [Typing history](https://github.com/JUrban/hol-light-miz3/blob/miz3-migration-47966-exporter-evidence/miz3-reference/proof-typing-history.tsv)

On the six ranked proofs, the new automatic exports took the explicit annotation count from 9,709 to 128. The complete Topology file returned with all 2,443 sequents matching. The automatic homeomorphism candidate also passed its independent check and used 35 annotations. The published version retains the one-annotation hand edit. [Ranked Topology replay](evidence/topology-ranked-typing-replay.json)

Printing a bound variable’s type at its binder reduced the six ranked Topology exports from 128 explicit type annotations to 54. The automatic homeomorphism candidate went from 35 to 11. All seven passed independent checking. Two complete replays exited after 1,685 matched sequents, before `SYLVESTER_DETERMINANT_IDENTITY`. [Binder annotation comparison](evidence/eager-taylor-and-replay-diagnostics.json)

Exporting the two local lemmas in `SYLVESTER_DETERMINANT_IDENTITY` separately reduced the parent proof from 65,829 to 931 bytes. The next complete Topology replay included the six smaller binder proofs and matched all 2,445 rewritten sequents. [Complete Topology replay](evidence/metric-and-card-original-replays.json)

The new export of `WEIERSTRASS_ADD_ASSOC` passed an independent check against the original HOL sequent. It uses 42 explicit type annotations, down from 29,917, and is 511,195 bytes. All 14 rewritten sequents matched during the complete file replay from the original EC driver prefix. [Rewritten theorem](https://github.com/JUrban/hol-light-miz3/blob/miz3-migration-47966-exporter-evidence/EC/weierstrass.ml#L2224)

`WEIERSTRASS_OF_JACOBIAN_ADD` went from 23,234 explicit type annotations to 47 and from 667,488 to 262,428 bytes. The independent reader matched the original HOL sequent. The original EC driver returned all 25 rewritten sequents in `EC/jacobian.ml`. [Jacobian replay receipt](evidence/jacobian-add-replay.json) · [Rewritten theorem](https://github.com/JUrban/hol-light-miz3/blob/miz3-migration-47966-exporter-evidence/EC/jacobian.ml#L2150)

`LNORM_RPOW`, at original line 369 of `Multivariate/lpspaces.ml`, has a Miz3 proof in the released tree. The file has 59 checked positions and a whole-file receipt. [Rewritten theorem](https://github.com/JUrban/hol-light-miz3/blob/miz3-migration-47966-exporter-evidence/Multivariate/lpspaces.ml#L2062)

The Fifteen Theorem article returned from the complete original loading context with all 961 embedded sequents matching. [Fifteen Theorem source](https://github.com/JUrban/hol-light-miz3/blob/miz3-migration-47966-exporter-evidence/Autoformalization/fifteen_theorem.ml)

The lexer handles the saved 152,178-byte export of `MERTENS_MANGOLDT_VERSUS_LOG` using constant stack space across tokens. The proof matched its full original HOL sequent independently, and all 16 rewritten sequents in `Examples/mangoldt.ml` matched during its original `100/pnt.ml` load. [Rewritten theorem](https://github.com/JUrban/hol-light-miz3/blob/miz3-migration-47966-exporter-evidence/Examples/mangoldt.ml#L2297)

The typed conversion initializer in `Quaternions/qnormalizer.hl` yielded all 14 selected local proofs automatically. The full file returned with 15 matched sequents under the original Quaternion driver. `REAL_NON_MONOTONE` went from 22,467 explicit type annotations to zero and from 545,269 to 214,024 bytes. The original `Multivariate/misc.ml` context returned with all 180 rewritten sequents matching. [Quaternion source](https://github.com/JUrban/hol-light-miz3/blob/miz3-migration-47966-exporter-evidence/Quaternions/qnormalizer.hl) · [Miscellaneous lemmas](https://github.com/JUrban/hol-light-miz3/blob/miz3-migration-47966-exporter-evidence/Multivariate/misc.ml)

The stack-safe lexer also let the original Apéry prefix through `SIGMA_DEF` return with all 47 rewritten sequents matching. The earlier attempts stopped after 44. A complete-file attempt matched the same 47 sequents before the process exited during the original, unreplaced suffix. [Apéry prefix receipt](evidence/apery-sigma-original-context-direct-replay.json) · [Complete Apéry attempt](evidence/gamma-and-pnt-ranked-typing-replays.json)

The pinned Apéry source also exited after `SIGMA_DEF` in a separate restoration of the same PNT context with the observer and Miz3 reader absent. A separate original-source replay with larger native and OCaml stacks reached `bdry_cert_eq` before exiting. [Expanded-stack replay](evidence/eager-taylor-and-replay-diagnostics.json) · [Original Apéry control](evidence/taylor-theorem-expression-and-local-batch-replay.json)

The Three Squares article returned in its original loading context with all 88 rewritten sequents matching. `TSQ_DISC1` timed out during export and remains in its original form. [Three Squares source](https://github.com/JUrban/hol-light-miz3/blob/miz3-migration-47966-exporter-evidence/Autoformalization/three_squares.ml)

The multivariate Taylor module returned in the original `Formal_ineqs/make.ml` context with 24 matched sequents, including 23 new automatic exports. The original Cauchy dependency replays also matched 74 sequents in PNT and 78 in Gamma after recovering seven saved proof texts. Eight quaternion calculation proofs passed automatic export, and the original driver returned all nine rewritten sequents in that file. [Taylor source](https://github.com/JUrban/hol-light-miz3/blob/miz3-migration-47966-exporter-evidence/Formal_ineqs/taylor/m_taylor.hl) · [Quaternion calculation source](https://github.com/JUrban/hol-light-miz3/blob/miz3-migration-47966-exporter-evidence/Quaternions/qcalc.hl)

New automatic exports for `EULER_MASCHERONI`, `LGAMMA` and `COMPLEX_DIFFERENTIABLE_AT_LGAMMA` reduced their combined count of explicit type annotations from 1,526 to zero. All 78 rewritten sequents matched in the original `Multivariate/gamma.ml` load. [Multivariate/gamma.ml proof text](https://github.com/JUrban/hol-light-miz3/blob/miz3-migration-47966-exporter-evidence/Multivariate/gamma.ml)

New automatic exports for `NEARZETA_CONVERGES_LEMMA`, `NEARZETA_CONVERGES`, `SUMS_GAMMA` and `NEWMAN_INGHAM_THEOREM` reduced their combined count of explicit type annotations from 3,858 to zero. All 74 rewritten sequents matched in the original `100/pnt.ml` load. [100/pnt.ml proof text](https://github.com/JUrban/hol-light-miz3/blob/miz3-migration-47966-exporter-evidence/100/pnt.ml)

The stack-safe lexer also let the original Apéry prefix through `SIGMA_DEF` return with all 47 rewritten sequents matching. The earlier attempts stopped after 44. [Apéry replay receipt](evidence/apery-sigma-original-context-direct-replay.json)

The two remaining selected Taylor theorem bindings exported automatically, and the original `Formal_ineqs/make.ml` driver matched all 26 rewritten sequents in that batch. The ledger records six retained calls used to generate proofs from polynomial inputs or array indexes. [Taylor theorem-expression replay](evidence/taylor-theorem-expression-and-local-batch-replay.json)

Six further Taylor proofs were exported automatically from local OCaml initializers. The original `Formal_ineqs/make.ml` driver matched all 32 rewritten sequents. [Taylor local proof recheck](evidence/eager-taylor-and-replay-diagnostics.json)

Seven local Homology proofs and ten local Padics proofs exported automatically. Their complete replays matched 329 and 71 sequents. The original bootstrap rechecks matched all 40 sequents in `define.ml`, 497 in `int.ml`, 30 in `ind_types.ml`, and 112 in `lists.ml`, including 19 new local proofs. Four ranked outputs in `Library/calc_real.ml` and `Examples/polylog.ml` went from 31,074 explicit annotations to 514. Three ranked outputs in Four Squares went from 21,428 to zero. The original Arithmetic driver matched 52 sequents, including four new local proofs. [Core, Homology, and typing replays](evidence/core-homology-and-typing-replays.json)

An isolated restoration of the original Apéry context through `bdry_cert_eq` reproduced a process crash while evaluating the original `BDRY_TARGET_ZERO` expression with theorem printing disabled. A handwritten certificate combined the existing cofactor equalities with kernel congruence and transitivity and proved the same conclusion with no hypotheses. The two runs started from the same saved context. [Apéry boundary certificate](evidence/apery-boundary-certificate.json) · [Reproduction script](replay_apery_boundary.py)

Cubedissection returned from its original Integration context with 21 automatic Miz3 proofs checked. `VALLEY_FACE_INTERIOR` timed out at 420 seconds during export. The observer recovered all eight selected Gamma initializer proofs inside composed `CONJ_PAIR o prove` calls, and all 92 rewritten sequents matched. The original transcendental driver returned with all 36 Machin sequents matching, including four automatic proofs from conversion initializers. [Cubedissection, Gamma, and Machin replays](evidence/cubedissection-gamma-and-machin-replays.json)

The new native Miz3 certificate uses a 473-byte proof block with the original HOL statement kept at its source position. A separate reader checked its full sequent, and the rewritten suffix loaded through `IRRATIONAL_ZETA3` from the exact prefix preceding the boundary. The certificate is counted as a hand edit. [Apéry native replay](evidence/apery-boundary-certificate.json)

Eighteen automatically exported Apéry suffix proofs matched the sequents collected by a separate ordinary source replay. The rewritten suffix returned with 19 Miz3 sequents matched, including the handwritten boundary certificate. The earlier original-prefix replay had matched 85 sequents before the boundary. [Apéry automated suffix replay](evidence/apery-automatic-suffix-replay.json)

The complete Paths replay matched 1,058 sequents, including 20 new local proofs. At its original early bootstrap position, Canon returned with all seven rewritten sequents matching, including three new initializer proofs. [Paths and Canon replays](evidence/paths-and-canon-replays.json)

Five core files from `arith.ml` through `grobner.ml` returned at their original bootstrap positions, with 310 sequents matched. The Geometry, two complex arithmetic, and Quaternion files returned with 734 sequents matched. A single whole-file replay matched all 104 Apéry sequents after loading the original PNT prerequisites. The Platonic Solids file returned with all 70 sequents matching. `MATRIX_BY_CRAMER` went from 242,052 to 2,090 proof bytes using the independently checked original tactic. [Core, Geometry, complex arithmetic, and Quaternion replays](evidence/core-geometry-complexes-quaternion-replays.json)

The original transcendence-of-e article matched all 175 rewritten sequents. The edition records 175 direct automatic receipts in that file. The one generated type-variable renumbering links both independently checked sequents in the archive. The checked original-tactic fallback recovered the finite-difference proof in Functionspaces. The exported proof uses 2,836 bytes, and all 310 rewritten sequents matched in the original driver. [Replay evidence](evidence/transcendental-e-original-sequents.json)

The original integer bootstrap replay matched all 497 sequents. The 314 automatic re-exports reduced explicit type annotations from 10,150 to 17. 6 new arithmetic initializers and two Functionspaces existence witnesses passed independent checking and full original-context loading. [Replay evidence](evidence/bootstrap-and-specification-witnesses.json)

Six automatic Rqe parity proofs reduced their combined type annotation count from 110,495 to zero. All 145 rewritten sequents matched in the original Rqe context. [Replay evidence](evidence/bootstrap-and-specification-witnesses.json)

The original trigonometric Series module contains two theorem bindings shadowed by later definitions with the same names. The exporter now captures both at their lexical positions. Both passed independent checking, and the original file replay matched all 64 rewritten sequents. [Replay evidence](evidence/shadowed-module-original-replays.json)

A checkpoint before `itab.ml` allowed the observer to record seven input-dependent prover calls in their original bootstrap positions. The compiler receipts cover both generations of `TAUT`, and record their distinct byte ranges. The HOL88 compatibility function and the predicate tautology rule also returned with compiler receipts. Independently checked local proofs were added to Determinants, Model, Permutation and Holby. [Replay evidence](evidence/bootstrap-generators-and-fixed-original-replays.json)

A retry of 26 Integration exporter timeouts recovered 22 automatic proofs. All 885 rewritten sequents matched in the complete file replay. The remaining four timeouts have exact selectors and independent run records. [Replay evidence](evidence/integration-original-timeout-recoveries.json)

The exporter now records an eager MESON proof when a later local proof cites it. Two Topology proof positions were recovered automatically, and the original file replay matched all 2,447 sequents. All 200 Pocklington proofs with previously unclassified origins passed automatic export and independent checking. Their explicit type annotations fell from 33,656 to 54, and the original driver matched all 201 rewritten sequents. Compiler receipts identify three input-dependent rules in the Vectors tutorial, set-theory bootstrap, and first-order logic. The original Maxima-backed Wilf-Zeilberger driver returned all 42 example theorems. The exporter recorded the unsupported generator expression at each position. [Replay evidence](evidence/original-lexical-and-automatic-replays.json)

A closed annotated local tactic can now be replayed as part of an existence proof. The first Qsort retry did not observe the selected witness. Its annotated variant was exported automatically, passed independent checking, and returned with all ten sequents in the original Permutation driver. A recovered Pair initializer also passed independent checking, and all 35 sequents matched at the original HOL bootstrap position. [Replay evidence](evidence/closed-tactic-and-bootstrap-witnesses.json)

Two closed proofs inside Jordan tactic functions now export at their original call positions. The original driver matched all 79 rewritten sequents, including the two recorded calls that exercise the tactics after load. The Formal Inequalities driver matched all 22 sequents in `more_float.hl`, including an automatic initializer proof. The same run reproduced an unbound private OCaml value when exporting `Arith_num.prod_lemma`. The pinned Tutorial session failed on undefined `CHEB_2` while compiling `CHEB_2N1` in two original loads. [Replay evidence](evidence/jordan-and-formal-local-original-proofs.json)

Six early source files returned at their original HOL bootstrap positions with 32 exact sequents matched. For `bool.ml`, a small checker runs the saved `ACCEPT_TAC` kernel expression before the full tactic layer loads. A separate original load of `bool.ml` returned the same `TRUTH` sequent. The retained theorem in `Rqe/examples.ml` was exported automatically and independently checked. The original source window returned with that theorem matching after the original `Rqe/make.ml` prerequisite. `Arith_num.prod_lemma` was recovered by unfolding the original numeric definition and checking the resulting identity with `NUM_RING`. The original Formal Inequalities driver matched all 63 Arith_num sequents. [Replay evidence](evidence/early-bootstrap-original-sequents-and-rqe-window.json)

The original Classical Logic bootstrap returned after all 44 rewritten sequents matched. Three proof texts use compact citations of the parsed original tactics. Each passed the independent Miz3 reader. The portable early checker also replays `ind_defs.ml` at its original position. [Replay evidence](evidence/class-original-bootstrap-compact-replay.json) · [Early checker](evidence/pre-class-checker.zip)

The Richter error examples matched all 36 phrases in the original interactive order. The rewritten proofs matched four complete HOL sequents, and all 18 intentional diagnostics matched byte for byte. [Phrase and diagnostic replay](evidence/richter-interactive-source-replay.zip) · [Portable runner](replay_richter_error_examples.py)

## Checkpoint reuse

The working DMTCP images live under `/project/.git/miz3-recovery/dmtcp`. The exporter shares an ordinary image across runs with the same ordered original dependencies. Restoring the saved Metric prerequisites took 1.10 seconds in the timeout retry. The saved PNT prerequisites took 3.01 seconds to restore in the typing re-export. [Checkpoint setup in the importer manual](../miz3/HOL_IMPORT.md#run-the-remaining-hol-light-developments)
