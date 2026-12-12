# HOL Light to Miz3 migration report

## Audited source edition 43,851

The exporter is usable for batch conversion of HOL Light developments that load in a supported original context. This edition places 43,851 independently checked proofs in 432 of the 677 original files. The original loading contexts returned 413 complete rewritten files. The source bundle preserves the original file paths, and its ledger accounts for all 677 files. The latest addition exported 43 local proofs in `Library/words.ml` automatically. The complete rewritten file returned with 853 matched sequents. The previous edition added 44 automatic proofs in the Apéry prefix through `AA_REC_ROW`. The longer Apéry load crashed in OCaml. [Release and downloads](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-43851) · [Audit manifest](migration-43851.json) · [Importer manual](../miz3/HOL_IMPORT.md)

The edition covers 37,565 of 41,537 detected literal proof calls (90.4%). The remainder includes calls in runtime theorem generators, loader failures, and exporter or checker failures. Review the file evidence for the original source ranges, available diagnostics, and replay commands where archived inputs support them. [Coverage CSV](https://github.com/JUrban/hol-light-miz3/releases/download/miz3-migration-43851/hol-light-miz3-original-file-coverage-43851.csv) · [File evidence ledger](https://github.com/JUrban/hol-light-miz3/releases/download/miz3-migration-43851/hol-light-miz3-file-evidence-43851.jsonl.gz)

## How much worked automatically

| Origin of the saved proof text | Proofs |
| --- | ---: |
| Automatic export with a direct proof and sequent receipt | 239 |
| Automatic export supported by the archived batch record | 21,512 |
| Explicitly recorded hand edit | 12 |
| Upstream Miz3 | 210 |
| Changed after an exporter receipt | 0 |
| Origin unclassified | 21,878 |
| **Total** | **43,851** |

The archive supports automatic generation of 21,751 published proofs (49.6%). The 21,878 unclassified proofs leave the overall human correction rate undetermined. Separately, 390 proofs ran in a repaired source context. That flag can overlap any proof origin. The four OCaml export and rendering modules contain 2,736 physical lines in this edition. The count includes blank lines and comments and covers `miz3_of_hol.ml`, `miz3_of_hol_input.ml`, `miz3_readable.ml`, and `miz3_readable_list.ml`. [Provenance by file](https://github.com/JUrban/hol-light-miz3/blob/miz3-migration-43851/miz3-reference/proof-provenance-by-file.tsv) · [Provenance history](https://github.com/JUrban/hol-light-miz3/blob/miz3-migration-43851/miz3-reference/proof-provenance-history.tsv)

To measure exporter improvements, track a fixed set of original proof selectors with a denominator that includes failed attempts. Record which proofs pass independent checking directly from the exporter, which need a hand edit, and which pass the check in the rewritten file. The per-proof provenance report records the evidence for the exact published proof text. [Per-proof provenance](https://github.com/JUrban/hol-light-miz3/blob/miz3-migration-43851/miz3-reference/proof-provenance-by-proof.tsv) · [Outstanding attempts](https://github.com/JUrban/hol-light-miz3/blob/miz3-migration-43851/miz3-reference/outstanding-bindings.tsv)

## Readability and the reported examples

On the same 2,443 proof selectors in `Multivariate/topology.ml`, the number of explicitly typed symbol occurrences fell from 178,300 to 114,428, a 35.8% reduction. The audited snapshots record fewer occurrences in 29 proofs. `HOMEOMORPHIC_MAPS_EUCLIDEAN_SPACE_EUCLIDEAN_GEN` went from 31 to 1, for `basis`, through a recorded hand edit. The count covers parenthesized type ascriptions on individual symbols in saved Miz3 text, including the theorem statement. [Earlier Topology snapshot](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-36732-topology-count-ranked) · [Rewritten theorem](https://github.com/JUrban/hol-light-miz3/blob/miz3-migration-43851/Multivariate/topology.ml#L2011) · [Counts by file](https://github.com/JUrban/hol-light-miz3/blob/miz3-migration-43851/miz3-reference/proof-typing-by-file.tsv) · [Counts by proof and symbol](https://github.com/JUrban/hol-light-miz3/blob/miz3-migration-43851/miz3-reference/proof-typing-symbols-by-proof.tsv) · [Typing history](https://github.com/JUrban/hol-light-miz3/blob/miz3-migration-43851/miz3-reference/proof-typing-history.tsv)

`LNORM_RPOW`, at original line 369 of `Multivariate/lpspaces.ml`, has a Miz3 proof in the released tree. The file has 59 checked positions and a whole-file receipt. [Rewritten theorem](https://github.com/JUrban/hol-light-miz3/blob/miz3-migration-43851/Multivariate/lpspaces.ml#L2062)
