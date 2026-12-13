"""Check the frozen paper sources, their dependency and optional external copies."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import tarfile

ROOT = Path(__file__).resolve().parents[1]
VENDOR = ROOT / "vendor/LeanMagneticConfinement"
EVIDENCE = ROOT / "verification"


def check_vendor():
    lock = json.loads((EVIDENCE / "infrastructure.json").read_text(encoding="utf-8"))
    listed = EVIDENCE / "infrastructure.sha256"
    if sha256(listed.read_bytes()).hexdigest() != lock["manifest_sha256"]:
        raise ValueError("Library file manifest changed")
    names = set()
    for line in listed.read_text(encoding="utf-8").splitlines():
        digest, path = line.split("  ", 1)
        file = VENDOR / path
        if (not file.resolve().is_relative_to(VENDOR.resolve()) or file.is_symlink()
                or sha256(file.read_bytes()).hexdigest() != digest):
            raise ValueError("Library file changed: " + path)
        names.add(path)
    if len(names) != lock["files"] or lock["path"] != VENDOR.relative_to(ROOT).as_posix():
        raise ValueError("Library file count or path changed")
    return lock


def git(folder, *args):
    return subprocess.check_output(["git", *args], cwd=folder, text=True).strip()


def compare_archive(path):
    record = json.loads((EVIDENCE / "manuscript.json").read_text(encoding="utf-8"))
    with tarfile.open(path, mode="r:gz") as tar:
        files = {}
        for entry in tar:
            if not entry.isfile():
                continue
            name = entry.name.removeprefix("./")
            if name in files:
                raise ValueError(f"Duplicate file {name}")
            if name == "main.tex" or name.startswith("anc/lean/"):
                files[name] = tar.extractfile(entry).read()
    if sha256(files["main.tex"]).hexdigest() != record["main_tex_sha256"]:
        raise ValueError("Manuscript digest differs from the companion revision")
    for package, folder in [("03_Lean_Infrastructure", VENDOR), ("04_Lean_Paper", ROOT)]:
        prefix = "anc/lean/" + package + "/"
        manifest = files[prefix + "verification/source.sha256"]
        if sha256(manifest).hexdigest() != record["packages"][package]:
            raise ValueError("Unexpected archived source list for " + package)
        for line in manifest.decode("utf-8").splitlines():
            digest, relative = line.split("  ", 1)
            original = files[prefix + relative]
            current = (folder / relative).read_bytes()
            if folder == ROOT and relative in ("lakefile.toml", "lake-manifest.json"):
                original_for_git = original.replace(b"../03_Lean_Infrastructure", b"vendor/LeanMagneticConfinement")
            else:
                original_for_git = original
            if sha256(original).hexdigest() != digest or current != original_for_git:
                raise ValueError(f"Different archive input {package}/{relative}")
    if sum(name.endswith(".lean") for name in files) != 688:
        raise ValueError("Unexpected Lean file set in archive")
    artifact = "identical gzip file" if sha256(path.read_bytes()).hexdigest() == record["submission_sha256"] else "different container"
    print(f"Manuscript and all 688 Lean files match ({artifact}).")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--library", type=Path, help="Also compare a separate tagged Git checkout")
    parser.add_argument("--arxiv", type=Path, help="Also compare a local manuscript source tarball")
    args = parser.parse_args()
    lock = check_vendor()
    sys.path.insert(0, str(VENDOR / "scripts"))
    from check_release import library, validate, require, verify_files
    a, canonical, upstream = library(VENDOR)
    b, owned, packages = validate(ROOT, 474, 1026, "garren_boozer_paper")
    require(not canonical.intersection(owned), "Canonical module owned by both packages")
    require(len(a.keys() | b.keys()) == 1032, "Unexpected union of the two audits")
    dep = packages.pop("magnetic_confinement")
    require(dep["type"] == "path" and dep["dir"] == lock["path"], "Wrong library path")
    require(f'path = "{lock["path"]}"' in (ROOT / "lakefile.toml").read_text(encoding="utf-8"),
            "Lake dependency path mismatch")
    require({k: (v["url"], v["rev"]) for k, v in packages.items()}
            == {k: (v["url"], v["rev"]) for k, v in upstream.items()}, "External dependency mismatch")
    require(lock["mathlib"] == packages["mathlib"]["rev"] and lock["toolchain"] ==
            (ROOT / "lean-toolchain").read_text().strip(), "Inconsistent toolchain metadata")
    text = (ROOT / "theorem_map.md").read_text(encoding="utf-8")
    names = set(re.findall(r"`((?:Geometry|NearAxis|Pressure|Vacuum|Generic)\.[\w.]+)`", text))
    require(len(names) == 52 and all("GarrenBoozer." + n in (a.keys() | b.keys()) for n in names),
            "Theorem map does not match the audit")
    verify_files(ROOT, EVIDENCE / "computations.sha256")
    if args.library:
        folder = args.library.resolve()
        require(git(folder, "rev-parse", "HEAD") == lock["commit"] ==
                git(folder, "rev-parse", lock["tag"] + "^{commit}"), "Library commit or tag mismatch")
        require(git(folder, "rev-parse", "HEAD^{tree}") == lock["git_tree"], "Library tree mismatch")
        verify_files(folder, EVIDENCE / "infrastructure.sha256")
        print("Separate library checkout matches tag, commit, tree and file digests.")
    if args.arxiv:
        compare_archive(args.arxiv)
    print("Verified the library lock, 52 mapped names and 1,032 distinct archived axiom sets.")


if __name__ == "__main__":
    main()
