#!/usr/bin/env python3
"""Publish an immutable sketch prerelease and compare its anonymous downloads."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
from urllib.error import HTTPError
from urllib.parse import quote
from urllib.request import Request, urlopen

from render_edition import digest, write


def publish(args):
    api = f"https://api.github.com/repos/{args.repository}"
    request_context = f"protocol=https\nhost=github.com\npath={args.repository}.git\n\n".encode()
    credentials = dict(line.split(b"=", 1) for line in subprocess.check_output(
        ["git", "credential", "fill"], input=request_context).splitlines())
    headers = {"User-Agent": "HOL-Light-Megalodon-sketch-edition", "Accept": "application/vnd.github+json",
               "X-GitHub-Api-Version": "2022-11-28", "Authorization": "Bearer " + credentials[b"password"].decode()}

    def request(url, method="GET", data=None, extra=None):
        if isinstance(data, dict):
            data = json.dumps(data).encode()
            extra = {"Content-Type": "application/json"}
        with urlopen(Request(url, method=method, data=data, headers={**headers, **(extra or {})}), timeout=240) as result:
            return json.load(result)

    try:
        release = request(f"{api}/releases/tags/{quote(args.tag)}")
    except HTTPError as error:
        if error.code != 404:
            raise
        release = next((r for r in request(f"{api}/releases?per_page=100") if r["tag_name"] == args.tag), None)
    if release is None:
        release = request(f"{api}/releases", "POST", {
            "tag_name": args.tag, "target_commitish": args.commit, "name": args.title,
            "body": args.notes.read_text(), "draft": True, "prerelease": True, "make_latest": "false"})
    if not release["prerelease"]:
        raise ValueError(f"existing release for {args.tag} is not a sketch prerelease")
    if release["draft"] and release["target_commitish"] != args.commit:
        raise ValueError(f"existing draft targets a different commit at {args.tag}")
    existing = {a["name"]: a for a in request(f"{api}/releases/{release['id']}/assets")}
    expected = {}
    for path in args.asset:
        size = path.stat().st_size
        expected[path.name] = (size, digest(path))
        if asset := existing.get(path.name):
            if asset["size"] != size or asset.get("digest") not in (None, "sha256:" + expected[path.name][1]):
                raise ValueError(f"different asset already published as {path.name}")
            continue
        if not release["draft"]:
            raise ValueError(f"published edition is missing {path.name}")
        url = release["upload_url"].partition("{")[0] + "?name=" + quote(path.name)
        with path.open("rb") as asset:
            receipt = request(url, "POST", asset, {"Content-Type": "application/octet-stream", "Content-Length": str(size)})
        if (receipt["name"], receipt["size"]) != (path.name, size):
            raise ValueError(f"upload receipt differs for {path.name}")
    if release["draft"]:
        release = request(f"{api}/releases/{release['id']}", "PATCH", {"draft": False, "make_latest": "false"})
    download = {}
    for asset in release["assets"]:
        name = asset["name"]
        if name not in expected:
            continue
        url = asset["browser_download_url"]
        checksum = sha256()
        size = 0
        anonymous = Request(url, headers={"User-Agent": "HOL-Light-Megalodon-download-check"})
        with urlopen(anonymous, timeout=240) as response:
            for block in iter(lambda: response.read(1024 * 1024), b""):
                checksum.update(block)
                size += len(block)
        if (size, checksum.hexdigest()) != expected[name]:
            raise ValueError(f"download differs for {name}")
        download[name] = {"url": url, "bytes": size, "sha256": checksum.hexdigest()}
    if download.keys() != expected.keys():
        raise ValueError("could not find all uploaded assets")
    report = {"github_release": release["html_url"], "tag": args.tag, "assets": download}
    write(args.receipt, (json.dumps(report, indent=2) + "\n").encode())
    print(release["html_url"])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repository", default="JUrban/hol-light-miz3")
    p.add_argument("--commit", required=True)
    p.add_argument("--tag", required=True)
    p.add_argument("--title", required=True)
    p.add_argument("--notes", type=Path, required=True)
    p.add_argument("--asset", type=Path, action="append", required=True)
    p.add_argument("--receipt", type=Path, required=True)
    args = p.parse_args()
    if not re.fullmatch(r"[0-9a-f]{40}", args.commit) or not args.tag.startswith("megalodon-sketch-"):
        p.error("supply the exact exporter commit and a megalodon-sketch-* tag")
    if len({a.name for a in args.asset}) != len(args.asset):
        p.error("asset names must be distinct")
    publish(args)


if __name__ == "__main__":
    main()
