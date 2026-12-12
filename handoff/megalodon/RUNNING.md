# Running the sketch exporter

This worker reads the checked Miz3 edition `miz3-migration-47317`. It verifies each selected proof and sequent hash before replay. A successful replay records the typed goal before and after each native step, local assumptions, lexical scope, theorem citations and unresolved tactic text. The renderer uses hol2mg's mapping registry, generated definitions, statement elaborator and Megalodon printer. The output preserves admitted intermediate claims and the outer theorem admission.

The [automated example sketches](generated-examples/) passed the pinned Megalodon checker. The four examples retain all 16 observed argument steps, with 14 local admissions and four outer admissions. The arithmetic proof keeps two existential eliminations and the witness `a + b`. The list proof keeps the predicate definition, empty case and induction step. The singleton proof keeps all five local claims. The `DIV_MONO` output keeps both branches and the sufficient claim in the nonzero branch. Each of the original three examples has a diff against its hand-written reference. Replacing the list induction conclusion with `P seq_nil` fails at `prove`.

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

## Replay a development

The archive replay can load an ordered sequence with repeated `--load` arguments, and `--source-scope` restores the observed source parser and theorem bindings. For a larger edition, stage the verified proof corpus, then run one source observer and fork isolated contexts using the loads recorded in its archived profile receipts.

```bash
python3 "$GUIDE/replay_archive.py" --host "$HOL_HOST" --corpus "$CORPUS" \
  --out "$MEGALODON_WORK/full" --prepare-only
python3 "$GUIDE/warm_replay.py" --host "$HOL_HOST" --corpus "$CORPUS" \
  --out "$MEGALODON_WORK/full" --context-jobs 3
```

`traces/` contains the typed proof tree and source replay receipt for each completed selector. The warm replay also records the context schedule, ordered load commands, source diagnostics and sampled RSS. Use `--only` to give selected source files their own run. `--hol2mg` records the typed statements and definitions exported from major developments for translation with their own declaration context.

`render_edition.py` writes individual sketches, accepted shards by original HOL path, the native checker context, actual checked inputs and diagnostics, and one ledger row per input selector. `summary.json` records checker, mapping, source and exporter identities, wall time, source bytes, retained steps and admissions. The ledger reports the native proof status from the pinned target manifest independently of sketch acceptance. It identifies header-only fallbacks and missing local steps explicitly. For context-specific mappings use the profile's ordered `profiles/*.json` settings and its typed export via `--profile` and `--export`.
