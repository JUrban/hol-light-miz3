# HOL Light to Miz3 migration report

## Audited source edition 44,759

The exporter is usable for batch conversion of HOL Light developments whose original loading context can be reproduced. This edition places 44,759 independently checked proofs in 446 of the 677 original files. The original loading contexts returned 427 complete rewritten files. The source bundle preserves the original file paths, and its ledger covers all 677 files. The two latest Jordan batches exported 46 proofs from local tactic and conversion initializers. The original Jordan driver returned with all 105 rewritten proofs in `tactics_ext2.ml` matched. [Release and downloads](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-44759) · [Audit manifest](migration-44759.json) · [Importer manual](../miz3/HOL_IMPORT.md)

The edition covers 38,400 of 41,537 detected literal proof calls (92.4%). The scan reports a parsing issue in 17 files. The remaining detected calls include runtime theorem generators and cases blocked during original loading, export or checking. The file ledger records original source ranges, available diagnostics, and replay commands where archived inputs support them. Group theory has whole-file evidence and coverage of all 1,183 detected calls. Ring theory has whole-file evidence and coverage of 2,064 of 2,065 detected calls, with one retained call inside `MONOMIAL_RULE`. [Coverage CSV](https://github.com/JUrban/hol-light-miz3/releases/download/miz3-migration-44759/hol-light-miz3-original-file-coverage-44759.csv) · [File evidence ledger](https://github.com/JUrban/hol-light-miz3/releases/download/miz3-migration-44759/hol-light-miz3-file-evidence-44759.jsonl.gz)

## How much worked automatically

| Origin of the saved proof text | Proofs |
| --- | ---: |
| Automatic export with a direct proof and sequent receipt | 1,006 |
| Automatic export supported by the archived batch record | 21,512 |
| Explicitly recorded hand edit | 12 |
| Upstream Miz3 | 210 |
| Changed after an exporter receipt | 0 |
| Origin unclassified | 22,019 |
| **Total** | **44,759** |

The archive supports automatic generation of 22,518 published proofs (50.3%). Of the 908 added positions since edition 43,851, 767 have direct automatic receipts and 141 have unclassified origins. The overall human correction rate is undetermined because 22,019 published proof origins are unclassified. The 12 recorded hand edits give a confirmed minimum. The separate flag for a repaired source context applies to 390 proofs and can overlap any proof origin. [Per-proof provenance](https://github.com/JUrban/hol-light-miz3/blob/miz3-migration-44759/miz3-reference/proof-provenance-by-proof.tsv) · [Provenance by file](https://github.com/JUrban/hol-light-miz3/blob/miz3-migration-44759/miz3-reference/proof-provenance-by-file.tsv) · [Provenance history](https://github.com/JUrban/hol-light-miz3/blob/miz3-migration-44759/miz3-reference/proof-provenance-history.tsv)

In one complete Probability batch, all 561 proof targets passed directly from the exporter without hand edits or source repairs. This covers 479 proofs in `expectation.ml` and 82 in `martingales.ml`. A separate load of the original driver prefix returned with all 561 rewritten sequents matching. The run also checked 57 declarations, which stay as original HOL code. [Probability release](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-44609) · [Per-proof receipts](https://github.com/JUrban/hol-light-miz3/blob/miz3-migration-44609/miz3-reference/proof-provenance-by-proof.tsv)

The download contains the exact importer sources that passed the native regression. Its four OCaml export and rendering modules contain 2,748 physical lines, including blank lines and comments. The count covers `miz3_of_hol.ml`, `miz3_of_hol_input.ml`, `miz3_readable.ml`, and `miz3_readable_list.ml`. [Bundled importer receipt](https://github.com/JUrban/hol-light-miz3/blob/miz3-migration-44759/miz3-reference/importer-runtime.json)

The first fixed-target comparison used five original proof positions in `Library/calc_real.ml`. The previous observer found three and the batch stopped because it could not find two proofs inside rewrite-rule lists. With the new partial-batch handling, the same observer exported the three it found and recorded the two missing targets. The revised observer found and exported all five. Every exported proof in those two runs passed independent checking and a complete rewritten-file load without hand edits. [Comparison results](evidence/calc-real-export-comparison.json) · [Initial archives](checkpoint/native-111.zip) · [Partial-batch archive](checkpoint/native-112.zip)

A second comparison used the same 31 applications of a local proof function in `Jordan/tactics_ext2.ml`, from the same original driver prefix. The earlier exporter observed zero. The revised exporter observed and converted all 31 without hand edits, and each passed independent checking and the complete rewritten-file load. The scoring script includes missing or failed targets in the denominator and records typing counts on the exact checked text. These two comparisons target specific exporter changes. A broader benchmark remains to be run. [Jordan comparison](evidence/jordan-local-prover-export-comparison.json) · [Tested local-prover revision](https://github.com/JUrban/hol-light-miz3/tree/1bad8fc30c8a0ebfa4bec68be963891e5c502d92/miz3) · [Scoring script](score_export_runs.py)

## Readability and the reported examples

On the same 2,443 proof selectors in `Multivariate/topology.ml`, the number of explicitly typed symbol occurrences fell from 178,300 to 114,428, a 35.8% reduction. The audited snapshots record fewer occurrences in 29 proofs. `HOMEOMORPHIC_MAPS_EUCLIDEAN_SPACE_EUCLIDEAN_GEN` went from 31 to 1, for `basis`, through a recorded hand edit. The count covers parenthesized type ascriptions on individual symbols in saved Miz3 text, including the theorem statement. [Earlier Topology snapshot](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-36732-topology-count-ranked) · [Rewritten theorem](https://github.com/JUrban/hol-light-miz3/blob/miz3-migration-44759/Multivariate/topology.ml#L2011) · [Counts by file](https://github.com/JUrban/hol-light-miz3/blob/miz3-migration-44759/miz3-reference/proof-typing-by-file.tsv) · [Counts by proof and symbol](https://github.com/JUrban/hol-light-miz3/blob/miz3-migration-44759/miz3-reference/proof-typing-symbols-by-proof.tsv) · [Typing history](https://github.com/JUrban/hol-light-miz3/blob/miz3-migration-44759/miz3-reference/proof-typing-history.tsv)

`LNORM_RPOW`, at original line 369 of `Multivariate/lpspaces.ml`, has a Miz3 proof in the released tree. The file has 59 checked positions and a whole-file receipt. [Rewritten theorem](https://github.com/JUrban/hol-light-miz3/blob/miz3-migration-44759/Multivariate/lpspaces.ml#L2062)
