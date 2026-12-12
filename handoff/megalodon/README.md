# Restarting Megalodon sketches from checked Miz3 proofs

[Exporter commands and automated example results](RUNNING.md)

## Goal for the worker

> /goal Build a fast batch exporter from the checked HOL Light Miz3 corpus to readable native Megalodon proof sketches. Keep the current Miz3 work running. Reuse the native Miz3 reader and the existing hol2mg statement, type and definition translator. Preserve the argument, local claims, cases, witnesses and dependencies. Admit unsolved steps explicitly. Begin with the three examples here, run the Core batch immediately afterwards, then process every available development. Use up to 20 CPUs and 60 GB RAM across both projects combined. Publish incremental, reproducible sketch editions with a per-selector ledger, checker results, example diffs, throughput, and precise reasons for any omissions. Finish this phase when every checked source position in a named edition has either a Megalodon-accepted sketch or specific evidence of a blocker. Keep the native proof status separate from sketch acceptance. Defer tactic reconstruction and full certification.

**Start with [the arithmetic example](examples/arith.miz) and [its target](examples/arith.mg).** Read [the implementation notes](IMPLEMENTATION.md) before choosing the extraction point. They explain how to get the typed claim tree while the reader already has the source context.

This handoff includes three hand-written reference sketches, the original checked Miz3 proofs, a checker script and a statement overlap audit. The worker's first implementation task is automatic translation of the intermediate claims. The existing `hol2mg` CLI can already regenerate all three outer statements from its committed Core data.

| Source and target | What the exporter must retain |
| --- | --- |
| [LE_ADD2](examples/arith.miz) → [arith.mg](examples/arith.mg) | A nested sufficient condition, two scoped existential eliminations and the witness `a + b`. |
| [REVERSE_REVERSE](examples/lists.miz) → [lists.mg](examples/lists.mg) | The predicate abbreviation, empty case, induction hypothesis and step, including the target's nonempty-carrier premise. |
| [LIST_OF_SET_SING](examples/sets.miz) → [sets.mg](examples/sets.mg) | The five claims for empty, singleton, longer, cons and uniqueness. The final statement permits an empty carrier. |

## Verified starting point

The worker's branch was read at [de7e8ec3](https://github.com/JUrban/hol-light-miz3/tree/de7e8ec3b76ba6fa61105f5f3e12d6f2ce02ee9d). Its Miz3 code, reference data and three example source files match [edition 47,317](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47317). Use the current worker checkout for new work. Pin each batch to a single edition and retain its input hashes.

I checked the proof and sequent bytes for all 47,317 selectors against the release indexes. The original source has the same HOL Light revision in both projects. Comparing the four same-revision `hol2mg` manifests produced the following **candidate lookup** counts. Profiles overlap, so a selector contributes to one row only.

| Best evidence for an existing target statement | Positions |
| --- | ---: |
| Typed sequent digest, name or alias, source file and line all match | 16,607 |
| Digest and name or alias match, source location differs or is missing | 1,849 |
| Digest alone matches a public entry | 303 |
| Matching digest has no public target | 298 |
| No matching digest in these four profiles | 28,260 |
| Total | 47,317 |

**First large batch** — 2,462 of the 16,607 same-site positions match Core. For all 2,462 I also serialized the actual typed terms in `generated/internal/core.jsonl` back into Miz3's sequent format and compared every byte successfully. This gives a concrete test set. Of the 16,607 across all profiles, 10,631 have the `readable-structured` presentation. Missing matches include material outside the old profiles, local proofs and open theorems. Generate statements from the new typed terms for these. An absent digest alone says nothing about whether the translator supports a formula.

The [compressed index](overlap-47317.tsv.gz) has one line per selector. Its last column lists the best candidate profiles, sanitized target names and mapping statuses. The original identity is the selector plus its edition and hashes. Verify the typed sequent and constant definitions in the corresponding theory before reusing a target. Identical spellings can denote different definitions in separate developments.

## Reproduce the three examples

Run from the root of a checkout containing this handoff. For the standalone ZIP set `GUIDE` to the extracted directory instead. Use Bash, Python 3, Git, Make, a C compiler and an OCaml environment with `ocamlopt`, `ocamllex`, `ocamlfind` and `yojson`. The two independent tools built here under OCaml 4.13.1. The worker can keep the existing OCaml 4.14.1 HOL setup. In an opam switch, install missing translator packages with `opam install -y ocamlfind yojson`.

```bash
export GUIDE="$PWD/handoff/megalodon"
export PROJECTS="$PWD/../mg-sketch-tools"
mkdir -p "$PROJECTS"
export HOL2MG="$PROJECTS/hol2mg"
export MEGALODON="$PROJECTS/Megalodon/bin/megalodon"

git clone --branch dev/proofs-v1 https://github.com/JUrban/hol2mg.git "$HOL2MG"
git -C "$HOL2MG" checkout --detach 4866a2b15988c1b278cb56b396b83997fe839b7b
git clone https://github.com/mgwiki/Megalodon.git "$PROJECTS/Megalodon"
git -C "$PROJECTS/Megalodon" checkout --detach e0fba57e1b7bcfb651536348ce962c3f47d33ec6
make -C "$HOL2MG"
(cd "$PROJECTS/Megalodon" && ./makeopt)
bash "$GUIDE/check-examples.sh"
```

Expected results are three public statements, zero translation errors, and three sketches accepted with explicit admissions. The script regenerates the headers in a temporary directory, compares each with the fixture and the public shard, and checks each sketch with the God1 signature and native infrastructure. A negative control replacing the induction goal `P (seq_cons h t)` with `P seq_nil` failed at `prove` in the pinned checker. This is a useful regression check for scope and goal alignment. Admissions still leave the mathematical claims open.

## Recompute the index or move to a later edition

Use the checked source tree as `EDITION`. It must contain `miz3-reference`. The optional proof ZIP must come from the same edition. The following commands reproduce the baseline in a checkout of this handoff branch. A current worker checkout can use the matching newer archive or omit `--corpus` for the statement comparison alone.

```bash
export EDITION="$PWD"
export CORPUS="$PROJECTS/checked-47317.zip"
curl -fL https://github.com/JUrban/hol-light-miz3/releases/download/miz3-migration-47317/hol-light-miz3-checked-corpus.zip -o "$CORPUS"
echo "2cbb3580f3dbc45539d86073b604dd30a3277c77d138b90f8acf240ba0fa3bd4  $CORPUS" | sha256sum -c -
python3 "$GUIDE/measure_overlap.py" "$EDITION" "$HOL2MG" --corpus "$CORPUS" > "$PROJECTS/overlap.tsv"
gzip -dc "$GUIDE/overlap-47317.tsv.gz" | cmp - "$PROJECTS/overlap.tsv"
```

For a standalone transfer, [download the matching source ZIP](https://github.com/JUrban/hol-light-miz3/releases/download/miz3-migration-47317/hol-light-miz3-source-release.zip) and point `EDITION` at its extracted `hol-light` directory. The final comparison applies to the baseline. For newer editions diff the two inventories by selector and hashes, including changes to existing proofs.

## Delivery criteria

- Publish a separate sketch tree grouped by original HOL path. Keep the checked Miz3 source, original statement modules and existing `Qed` proofs available. Link each sketch to the exact source position and item in the original `.miz` file.
- Count accepted structured sketches, accepted direct single-step sketches, header-only fallbacks, missing mappings, source-context failures and target-check failures separately. Show intermediate claims retained versus observed, admission counts, wall time and unique original bytes covered. A header followed immediately by `Admitted.` for a multi-step proof counts as a fallback.
- The first milestone is automated, checker-accepted versions of the three examples without theorem-name-specific code. Scale immediately to Core, then to the full edition. Fix recurring classes of failures and keep unrelated jobs moving.
- Record unresolved cases with the selector, source and target fragments, input hashes, failing command and first diagnostic. Keep progress across runs. Save the mapping and checker revisions beside each edition.

[Source migration report](https://github.com/JUrban/hol-light-miz3/blob/de7e8ec3b76ba6fa61105f5f3e12d6f2ce02ee9d/handoff/REPORT.md) · [hol2mg design](https://github.com/JUrban/hol2mg/blob/4866a2b15988c1b278cb56b396b83997fe839b7b/docs/DESIGN.md) · [Pinned dependencies](https://github.com/JUrban/hol2mg/blob/4866a2b15988c1b278cb56b396b83997fe839b7b/profiles/lock.json)
