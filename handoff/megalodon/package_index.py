#!/usr/bin/env python3
"""Package the complete position ledger and links to the checked sketch releases."""

import argparse
from collections import Counter
import csv
from hashlib import sha256
import json
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

from render_edition import TREE, checker_command, digest, revision, write


def checked_identity(row):
    translation, checker = row["translation"], row["megalodon"]
    if not checker["accepted"]:
        raise ValueError(f"missing checker acceptance at {row['selector']}")
    return (row["status"], row["proof_sha256"], row["sequent_sha256"], tuple(row["original"]),
            translation["statement"], translation.get("fragment_sha256"), Path(translation["file"]).name,
            checker["shard_sha256"], checker.get("memory_limit_bytes"))


def archived_checks(archive):
    members = set(archive.namelist())
    checked = {}
    with archive.open("ledger.jsonl") as rows:
        for line in rows:
            row = json.loads(line)
            if not row["status"].startswith("accepted_"):
                continue
            selector = row["selector"]
            translation, checker = row["translation"], row["megalodon"]
            paths = [translation["file"], checker["log"], f"checks/{checker['shard_sha256']}.mg"]
            if selector in checked or any(path not in members for path in paths):
                raise ValueError(f"incomplete checker evidence in {archive.filename} for {selector}")
            checked[selector] = checked_identity(row)
    return checked


def archive_index(index, source, releases, output):
    summary = json.loads((index / "summary.json").read_text())
    reference = source / "miz3-reference"
    if summary["source_commit"] != (reference / "revision.txt").read_text().strip():
        raise ValueError("consolidated ledger uses a different original HOL Light revision")
    with (reference / "source-proofs.tsv").open(newline="") as stream:
        original = {row["selector"]: (row["proof_sha256"], row["sequent_sha256"])
                    for row in csv.DictReader(stream, delimiter="\t")}
    if len(original) != summary["source_positions"]:
        raise ValueError("consolidated ledger does not cover every checked source position")

    publications = {}
    for folder, artifact, receipt in releases:
        publication = json.loads(receipt.read_text())
        asset = publication["assets"][artifact.name]
        if (artifact.stat().st_size, digest(artifact)) != (asset["bytes"], asset["sha256"]):
            raise ValueError(f"sketch ZIP differs from its verified download at {artifact}")
        with ZipFile(artifact) as archive:
            if json.loads(archive.read("summary.json")) != json.loads((folder / "summary.json").read_text()):
                raise ValueError(f"published archive uses a different checker edition at {folder}")
            published_checks = archived_checks(archive)
        publications[str(folder.resolve())] = dict(publication, checker_archive=artifact.name), published_checks
    published = {}
    for i, edition in enumerate(summary["editions"]):
        folder = edition.pop("edition")
        edition["input_set"] = Path(folder).name
        if folder in publications:
            edition["publication"], published[i] = publications.pop(folder)
    if publications:
        raise ValueError(f"release inputs absent from the consolidated ledger: {sorted(publications)}")
    for run in summary["source_runs"]:
        run["input_set"] = Path(run.pop("run")).name

    summary["index_exporter_commit"] = revision(TREE)
    instructions = (
        "# HOL Light Megalodon sketch coverage\n\n"
        "`ledger.jsonl` maps every checked source position to its best available result and retains "
        "the other source and translation attempts. `selected_edition` is an index in `summary.json` "
        "under `editions`. The `checker_archive` entry selects the exact sketch ZIP from a release. "
        "Each accepted row identifies its checker receipt inside that archive.\n\n"
        "The [checked Miz3 source edition](https://github.com/JUrban/hol-light-miz3/releases/tag/miz3-migration-47317) "
        "provides the original sequent and source proof bytes. The "
        "[exporter instructions](https://github.com/JUrban/hol-light-miz3/blob/"
        f"{summary['index_exporter_commit']}/handoff/megalodon/RUNNING.md) describe the native reader, "
        "the Megalodon checker and the source and mapping diagnostics.\n"
    ).encode()
    summary_bytes = (json.dumps(summary, indent=2, sort_keys=True) + "\n").encode()

    output.parent.mkdir(parents=True, exist_ok=True)
    temporary = output.with_suffix(output.suffix + ".tmp")
    counts = Counter()
    ledger_hash = sha256()
    with ZipFile(temporary, "w", compression=ZIP_DEFLATED, compresslevel=3) as archive:
        ledger_entry = ZipInfo("ledger.jsonl")
        ledger_entry.compress_type = ZIP_DEFLATED
        with (index / "ledger.jsonl").open() as source_rows, archive.open(ledger_entry, "w", force_zip64=True) as ledger:
            for line in source_rows:
                row = json.loads(line)
                selector = row["selector"]
                if original.pop(selector, None) != (row["proof_sha256"], row["sequent_sha256"]):
                    raise ValueError(f"different source identity or duplicate ledger row at {selector}")
                status = row["status"]
                counts[status] += 1
                if status.startswith("accepted_"):
                    checks = published.get(row["selected_edition"], {})
                    if checks.get(selector) != checked_identity(row):
                        raise ValueError(f"accepted row differs from its published checker archive at {selector}")
                if result := row.get("megalodon"):
                    checksum = result["shard_sha256"]
                    result["log"] = f"checks/{checksum}.log"
                    result["command"] = checker_command("tools/mgcheck.sh", f"checks/{checksum}.mg", result.get("memory_limit_bytes"))
                if translation := row.get("translation"):
                    if filename := translation.get("file"):
                        translation["file"] = "fragments/" + Path(filename).name
                data = (json.dumps(row, sort_keys=True) + "\n").encode()
                ledger.write(data)
                ledger_hash.update(data)
        if original or dict(counts) != summary["status"]:
            raise ValueError("consolidated ledger positions or counts differ from the summary")
        members = {"README.md": instructions, "summary.json": summary_bytes}
        for name, data in members.items():
            archive.writestr(ZipInfo(name), data, compress_type=ZIP_DEFLATED, compresslevel=3)
        hashes = {name: sha256(data).hexdigest() for name, data in members.items()}
        hashes["ledger.jsonl"] = ledger_hash.hexdigest()
        manifest = "".join(f"{checksum}  {name}\n" for name, checksum in sorted(hashes.items()))
        archive.writestr(ZipInfo("SHA256SUMS"), manifest)
    with ZipFile(temporary) as archive:
        if archive.testzip() is not None:
            raise ValueError("could not verify the packaged consolidated ledger")
    temporary.replace(output)
    write(output.with_suffix(output.suffix + ".sha256"), f"{digest(output)}  {output.name}\n".encode())


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--index", type=Path, required=True)
    p.add_argument("--edition", type=Path, default=TREE)
    p.add_argument("--release", type=Path, nargs=3, action="append", default=[], metavar=("INPUT_SET", "ZIP", "RECEIPT"))
    p.add_argument("--out", type=Path, required=True)
    args = p.parse_args()
    archive_index(args.index, args.edition, args.release, args.out)


if __name__ == "__main__":
    main()
