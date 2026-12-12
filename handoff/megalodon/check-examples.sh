#!/usr/bin/env bash
# Run with HOL2MG and MEGALODON set to absolute paths.
set -euo pipefail
: "${HOL2MG:?set HOL2MG to the hol2mg checkout}"
: "${MEGALODON:?set MEGALODON to the pinned binary}"
export MEGALODON
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
(
    cd "$HOL2MG"
    bin/hol2mg translate --export generated/internal/core.jsonl --sig mglib/God1.mgs \
        --mappings mappings/core.json,mappings/lists.json --profile core \
        --srcindex generated/internal/core.srcindex.json --known-props generated/public/core/known_props.txt \
        --only LE_ADD2,REVERSE_REVERSE,LIST_OF_SET_SING --out "$tmp/regenerated"
)
for shard in arith lists sets; do
    source_file="$here/examples/$shard.mg"
    header=$(grep '^Theorem ' "$source_file")
    grep -Fxq -- "$header" "$HOL2MG/generated/public/core/$shard.mg"
    grep -Fxq -- "$header" "$tmp/regenerated/$shard.mg"
    cat "$HOL2MG"/mglib/native/{prelude,finseq,order,logic}.mg \
        "$HOL2MG/generated/public/core/_definitions.mg" "$source_file" > "$tmp/$shard.mg"
    "$HOL2MG/tools/mgcheck.sh" "$tmp/$shard.mg" > "$tmp/$shard.log" 2>&1 || {
        tail -n 12 "$tmp/$shard.log" >&2
        exit 1
    }
    grep -Fq 'Everything looks good' "$tmp/$shard.log" || {
        tail -n 12 "$tmp/$shard.log" >&2
        exit 1
    }
    echo "$shard accepted as an admitted sketch"
done
