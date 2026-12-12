#!/usr/bin/env python3
"""Exercise the checker and outer statement gate with three negative controls."""

import argparse
import json
import os
from pathlib import Path
import subprocess

from render_edition import CHECKER_MEMORY_GB, HERE, build, checker_command, read_lines, write


def run(args):
    args.out.mkdir(parents=True, exist_ok=True)
    prefix = (args.examples / "native-context.mg").read_bytes()
    example = (HERE / "generated-examples/lists.mg").read_text()
    sentence = "prove P (seq_cons h t)."
    if example.count(sentence) != 1:
        raise ValueError("list example does not contain its induction conclusion")
    controls = [
        ("wrong-goal", "prove P seq_nil.", "does not match the current claim"),
        ("unbound-variable", "prove P (seq_cons absent t).", "absent"),
    ]
    for name, mutation, message in controls:
        path = args.out / (name + ".mg")
        write(path, prefix + b"\n" + example.replace(sentence, mutation).encode())
        cmd = checker_command(args.hol2mg / "tools/mgcheck.sh", path, CHECKER_MEMORY_GB * 10**9)
        result = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                env=dict(os.environ, MEGALODON=str(args.megalodon / "bin/megalodon")))
        write(args.out / (name + ".log"), result.stdout)
        log = result.stdout.decode(errors="replace")
        if "Everything looks good." in log or message not in log:
            raise ValueError(f"{name} did not fail as expected")

    translator, _ = build(args.hol2mg)
    records = read_lines(args.examples / "render-index.jsonl")
    list_row = next(row for row in records if row["name"] == "REVERSE_REVERSE")
    list_row["statement"] = "False"
    index = args.out / "wrong-statement.jsonl"
    write(index, (json.dumps(list_row) + "\n").encode())
    rendering = args.out / "wrong-statement"
    subprocess.run([str(translator), "translate", "--export", "generated/internal/core.jsonl",
                    "--sig", "mglib/God1.mgs", "--mappings", "mappings/core.json,mappings/lists.json",
                    "--profile", "core", "--only", "REVERSE_REVERSE", "--sketch-index", str(index),
                    "--out", str(rendering)], cwd=args.hol2mg, check=True)
    result, = read_lines(rendering / "render.jsonl")
    if result["status"] != "translation_failure" or "differs from pinned public statement" not in result["diagnostic"]:
        raise ValueError("statement gate accepted a changed outer proposition")
    print("Rejected a wrong proof goal, an unbound local variable, and a changed public statement.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--hol2mg", type=Path, required=True)
    p.add_argument("--megalodon", type=Path, required=True)
    p.add_argument("--examples", type=Path, required=True, help="rendered examples edition")
    p.add_argument("--out", type=Path, required=True)
    args = p.parse_args()
    for field in ("hol2mg", "megalodon", "examples", "out"):
        setattr(args, field, getattr(args, field).resolve())
    run(args)


if __name__ == "__main__":
    main()
