#!/usr/bin/env python3
"""Package the exact sketch inputs, checker receipts and typed proof sidecars."""

import argparse
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

from render_edition import TREE, TYPED_SOURCE, checker_command, digest, read_lines, write
from measure_overlap import serialize_core


def archive_edition(edition, traces, target, typed_export=None):
    summary = json.loads((edition / "summary.json").read_text())
    commit = summary["exporter_commit"]
    for filename, field in (("sketch.ml", "renderer_sha256"), ("hol2mg.patch", "translator_patch_sha256")):
        version = subprocess.check_output(["git", "show", f"{commit}:handoff/megalodon/{filename}"], cwd=TREE)
        if sha256(version).hexdigest() != summary[field]:
            raise ValueError(f"edition used different {filename} from its pinned exporter commit {commit}")
    ledger = read_lines(edition / "ledger.jsonl")
    if len(ledger) != summary["checked_source_positions"] or dict(Counter(r["status"] for r in ledger)) != summary["status"]:
        raise ValueError("edition ledger and summary disagree")
    if not any(r["status"].startswith("accepted_") for r in ledger):
        raise ValueError("expected a checker-verified edition")

    reports = {}
    for row in ledger:
        if result := row.get("megalodon"):
            log = Path(result["log"])
            source = log.parent / "shard.mg"
            key = result["shard_sha256"]
            if key not in reports:
                if digest(source) != key:
                    raise ValueError(f"different checker input for {row['selector']}")
                reports[key] = (source, log)
            result["log"] = f"checks/{key}.log"
            result["command"] = checker_command("tools/mgcheck.sh", f"checks/{key}.mg", result.get("memory_limit_bytes"))
        if translation := row.get("translation"):
            if filename := translation.get("file"):
                translation["file"] = "fragments/" + filename

    target.parent.mkdir(parents=True, exist_ok=True)
    temporary = target.with_suffix(target.suffix + ".tmp")
    members = {}
    with ZipFile(temporary, "w") as archive:
        def add(name, data):
            path = Path(name)
            if path.is_absolute() or ".." in path.parts or name in members:
                raise ValueError(f"invalid edition member {name}")
            archive.writestr(ZipInfo(name), data, compress_type=ZIP_DEFLATED, compresslevel=3)
            members[name] = sha256(data).hexdigest()

        instructions = (
            "# HOL Light Megalodon sketch edition\n\n"
            "`sketches/` groups accepted fragments by original HOL Light path. `fragments/` preserves each "
            "printed candidate. `ledger.jsonl` maps source selectors and their proof hashes to sketch status, "
            "diagnostics and checker receipts. Accepted sketches contain explicit admissions.\n\n"
            "`checks/` pairs the actual Megalodon input for each checked group with its log. "
            "Use `tools/mgcheck.sh` from the pinned hol2mg checkout with the pinned checker to reproduce a receipt. "
            "`native-context.mg` provides the shared prelude and generated definitions. "
            "The optional `traces/` contains typed argument steps retained by the native reader. "
            "`source/` preserves available original loader evidence.\n\n"
            "Rebuild the source replay and translator using the [pinned exporter instructions]"
            f"(https://github.com/JUrban/hol-light-miz3/blob/{commit}/handoff/megalodon/RUNNING.md). "
            "The [checked Miz3 source edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47317) "
            "contains the standalone source proofs and exact sequents.\n")
        add("README.md", instructions.encode())
        add("native-context.mg", (edition / "native-context.mg").read_bytes())
        if typed_export is not None:
            data = typed_export.read_bytes()
            if sha256(data).hexdigest() != summary["translator_input_sha256"]:
                raise ValueError("packaged profile differs from the translator input")
            add("profile/hol2mg-source.jsonl", data)
        for i, (folder, evidence) in enumerate(summary.get("source_evidence", {}).items(), 1):
            root = Path(folder)
            for name, expected in evidence.items():
                if Path(name).name != name:
                    raise ValueError(f"invalid source evidence name {name}")
                data = (root / name).read_bytes()
                if sha256(data).hexdigest() != expected:
                    raise ValueError(f"different source evidence for {root / name}")
                add(f"source/{i}-{root.name}/{name}", data)
        sketches = defaultdict(list)
        checked_fragments = defaultdict(list)
        for row in sorted(ledger, key=lambda row: row["selector"]):
            translation = row.get("translation") or {}
            if filename := translation.get("file"):
                fragment = (edition / "rendered" / Path(filename).name).read_bytes()
                fragment_hash = sha256(fragment).hexdigest()
                if translation.get("fragment_sha256", fragment_hash) != fragment_hash:
                    raise ValueError(f"different printed sketch for {row['selector']}")
                add(filename, fragment)
                if row["status"].startswith("accepted_"):
                    sketches[row["file"]].append((row["original"], row["selector"], fragment))
                    checked_fragments[row["megalodon"]["shard_sha256"]].append(fragment)
            if traces and row["source_replay"]["status"] in TYPED_SOURCE:
                filename = row["key"] + ".json"
                expected = row["source_replay"].get("trace_sha256")
                choices = (folder / filename for folder in traces)
                path = next((p for p in choices if p.is_file() and (expected is None or digest(p) == expected)), None)
                if path is None:
                    raise ValueError(f"missing exact typed trace for {row['selector']}")
                data = path.read_bytes()
                payload = json.loads(data)
                if payload["selector"] != row["selector"] or sha256(serialize_core(payload)).hexdigest() != row["sequent_sha256"]:
                    raise ValueError(f"different typed trace for {row['selector']}")
                add("traces/" + path.name, data)
        for file, fragments in sorted(sketches.items()):
            add("sketches/" + file + ".mg", b"\n".join(fragment for _, _, fragment in sorted(fragments)))
        for key, (source, log) in sorted(reports.items()):
            data = source.read_bytes()
            if any(fragment not in data for fragment in checked_fragments[key]):
                raise ValueError(f"printed fragment missing from its checker input {key}")
            add(f"checks/{key}.mg", data)
            add(f"checks/{key}.log", log.read_bytes())
        add("ledger.jsonl", "".join(json.dumps(row, sort_keys=True) + "\n" for row in ledger).encode())
        add("summary.json", (json.dumps(summary, indent=2, sort_keys=True) + "\n").encode())
        add("SHA256SUMS", "".join(f"{h}  {name}\n" for name, h in sorted(members.items())).encode())
    with ZipFile(temporary) as archive:
        if len(archive.namelist()) != len(members) or archive.testzip() is not None:
            raise ValueError("could not verify the packaged sketch edition")
    temporary.replace(target)
    write(target.with_suffix(target.suffix + ".sha256"), f"{digest(target)}  {target.name}\n".encode())


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--edition", type=Path, required=True)
    p.add_argument("--traces", type=Path, action="append", help="directory of typed traces used by the renderer")
    p.add_argument("--typed-export", type=Path, help="include the exact profile statements and definitions")
    p.add_argument("--out", type=Path, required=True)
    args = p.parse_args()
    archive_edition(args.edition, args.traces, args.out, args.typed_export)


if __name__ == "__main__":
    main()
