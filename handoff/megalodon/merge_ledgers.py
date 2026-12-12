#!/usr/bin/env python3
"""Join several sketch edition ledgers by verified source position."""

import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path

from render_edition import SOURCE_AUTHORITY, digest, jsonl, read_lines, read_source_receipt, write


PRIORITY = {
    "accepted_structured": 9,
    "accepted_direct": 8,
    "accepted_header_only": 7,
    "target_check_failure": 6,
    "awaiting_checker": 5,
    "translation_failure": 4,
    "missing_mapping": 3,
    "source_context_failure": 2,
    "source_load_failure": 2,
    "timeout": 2,
}


def quality(row):
    translation = row.get("translation") or {}
    return (PRIORITY.get(row["status"], 0), translation.get("retained", 0),
            -len(translation.get("omissions", [])), row["source_replay"]["status"] == "checked")


def coverage(rows):
    intervals = defaultdict(set)
    metrics = Counter()
    for row in rows:
        if row["status"] in {"accepted_structured", "accepted_direct"}:
            intervals[row["file"]].add(tuple(row["original"]))
        if row["status"] == "accepted_structured":
            translation = row["translation"]
            metrics["steps_retained"] += translation.get("retained", 0)
            metrics["steps_observed"] += translation.get("observed", 0)
            metrics["local_admissions"] += translation.get("local_admissions", 0)
    for file in intervals.values():
        end = 0
        for lo, hi in sorted(file):
            metrics["original_bytes_with_proof_sketch"] += max(hi - max(lo, end), 0)
            end = max(hi, end)
    return dict(metrics)


def run(inputs, output, source_runs):
    rows = {}
    attempts = {}
    inputs_meta = []
    for folder in inputs:
        summary = json.loads((folder / "summary.json").read_text())
        ledger = folder / "ledger.jsonl"
        meta = {"profile": summary["profile"], "ledger_sha256": digest(ledger),
                "edition": str(folder.resolve()), "source_commit": summary["source_commit"],
                "summary_sha256": digest(folder / "summary.json"),
                "exporter_commit": summary.get("exporter_commit"),
                "translator_input_sha256": summary.get("translator_input_sha256"),
                "checker_commit": summary.get("checker_commit")}
        if inputs_meta and inputs_meta[0]["source_commit"] != meta["source_commit"]:
            raise ValueError(f"different HOL Light revision in {folder}")
        entry = len(inputs_meta)
        inputs_meta.append(meta)
        for row in read_lines(ledger):
            selector = row["selector"]
            if old := rows.get(selector):
                if any(old[k] != row[k] for k in ("proof_sha256", "sequent_sha256", "original")):
                    raise ValueError(f"different source identity for {selector}")
            evidence = {"edition": entry, "status": row["status"], "source_replay": row["source_replay"]}
            if translation := row.get("translation"):
                evidence["translation"] = translation.get("diagnostic") or translation.get("status")
            if checker := row.get("megalodon"):
                evidence["check_input_sha256"] = checker["shard_sha256"]
                if checker["diagnostic"]:
                    evidence["checker_diagnostic"] = checker["diagnostic"]
            attempts.setdefault(selector, []).append(evidence)
            if old is None or quality(row) > quality(old):
                rows[selector] = dict(row, selected_edition=entry)
    status = Counter(row["status"] for row in rows.values())
    selected = [dict(row, attempts=attempts[selector]) for selector, row in sorted(rows.items())]
    source_meta = []
    source_status = Counter()
    if source_runs:
        source_attempts = defaultdict(list)
        for folder in source_runs:
            index = folder / "inputs.jsonl"
            provenance = {name: digest(folder / name) for name in (
                "context-membership.jsonl", "borrowed-checkpoint.json", "resource-stop.json",
                "source-failed", "source-first-error.txt", "source-returned", "source-compatibility.json")
                          if (folder / name).is_file()}
            source_meta.append({"run": str(folder.resolve()), "input_index_sha256": digest(index), "provenance": provenance})
            interrupted = folder / "resource-stop.json"
            interruption = json.loads(interrupted.read_text()) if interrupted.is_file() else None
            for candidate in read_lines(index):
                selector = candidate["selector"]
                row = rows.get(selector)
                if row is None:
                    continue
                if any(row[key] != candidate[key] for key in ("proof_sha256", "sequent_sha256", "original")):
                    raise ValueError(f"different source identity for {selector} in {folder}")
                receipt = read_source_receipt(folder, candidate)
                if receipt["status"] == "pending" and interruption:
                    reason = interruption.get("diagnostic", "original source run stopped before this selector returned")
                    receipt = {"status": "source_run_interrupted", "diagnostic": reason,
                               "receipt_sha256": provenance["resource-stop.json"]}
                if receipt["status"] != "pending":
                    source_attempts[selector].append(dict(receipt, run=len(source_meta) - 1))
        for row in selected:
            row["source_attempts"] = source_attempts.get(row["selector"], [])
            best = max([row["source_replay"], *row["source_attempts"]], key=lambda r: SOURCE_AUTHORITY.get(r["status"], 1))
            source_status[best["status"]] += 1
    jsonl(output / "ledger.jsonl", selected)
    summary = {"source_commit": inputs_meta[0]["source_commit"], "source_positions": len(rows),
               "status": dict(status), "coverage": coverage(selected), "editions": inputs_meta,
               "source_runs": source_meta, "source_status": dict(source_status)}
    write(output / "summary.json", (json.dumps(summary, indent=2) + "\n").encode())
    print(json.dumps({"source_positions": len(rows), "status": dict(status)}))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--input", type=Path, required=True, action="append")
    p.add_argument("--source", type=Path, action="append", default=[], help="include native reader receipts from this run")
    p.add_argument("--out", type=Path, required=True)
    args = p.parse_args()
    run(args.input, args.out, args.source)


if __name__ == "__main__":
    main()
