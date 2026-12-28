"""Build, audit dependencies and replay every local proof module."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
os.environ.update(LEAN_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1")
allowed = {"propext", "Classical.choice", "Quot.sound"}
counts = {"dense":370}

def require(test, message):
    if not test:
        raise SystemExit(message)

def check(name):
    path = root / "lean" / name
    def output(*args):
        return subprocess.check_output(args, cwd=path, text=True)
    entries = dict(row.split("  ",1)[::-1] for row in
                   (path/"SOURCE.sha256").read_text().splitlines())
    files = {"Audit.lean","Inspect.lean","RankLab.lean","lakefile.toml",
             "lean-toolchain","lake-manifest.json"} | {
                str(p.relative_to(path)) for p in (path/"RankLab").rglob("*.lean")}
    require(set(entries)==files, "Incorrect source manifest "+name)
    def verify():
        for file, expected in entries.items():
            data = (path/file).read_bytes()
            require(hashlib.sha256(data).hexdigest()==expected, "Hash mismatch "+file)
            if file.endswith(".lean"):
                require(not re.search(rb'\b(sorry|admit|axiom|native_decide|implemented_by|extern)\b',data),
                        "Review local trust or placeholder in "+file)
    verify()
    version = output("lean","--version")
    require("4.37.1" in version and "6be762c4573d467cf3159beda61a8e74cc269a36" in version, version)
    deps = json.loads((path/"lake-manifest.json").read_text())["packages"]
    require(len(deps)==9, "Dependency count")
    if not (path/".lake/packages/mathlib").exists():
        subprocess.run(["lake","exe","cache","get"],cwd=path,check=True)
    verify()
    for dep in deps:
        def git(*args):
            return output("git","-C",".lake/packages/"+dep["name"],*args).strip()
        require(git("rev-parse","HEAD")==dep["rev"] and not git("status","--porcelain"),
                "Dependency mismatch "+dep["name"])
    subprocess.run(["lake","build","RankLab"],cwd=path,check=True)
    named = output("lake","env","lean","Audit.lean")
    requested = re.findall(r"^#print axioms (\S+)",(path/"Audit.lean").read_text(),re.M)
    seen = []
    for line in named.splitlines():
        match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)",line)
        require(match is not None, "Unrecognised audit line "+line)
        seen.append(match[1])
        if match[2]:
            require(set(match[2].split(", ")) <= allowed,line)
    require(seen==requested and len(set(seen))==len(seen)==counts[name],"Incomplete named audit")
    audit = output("lake","env","lean","Inspect.lean")
    modules = {f[:-5].replace("/",".") for f in files if f.startswith("RankLab")}
    require(set(re.findall(r"^(RankLab[\w.]*) \d+$",audit,re.M)) == modules,"Incomplete import closure")
    require("reachable " in audit and all(a in audit for a in allowed),"Missing traversal")
    replay = subprocess.check_output(["lake","env","leanchecker","--verbose","RankLab"],
                                    cwd=path,text=True,stderr=subprocess.STDOUT)
    require(set(re.findall(r"^replaying (RankLab[\w.]*)\s*$",replay,re.M))==modules,"Replay incomplete")
    verify()
    print(name, len(modules), "modules,",len(seen),"names,",audit.splitlines()[-2:],flush=True)
    print("Axiom report SHA-256",hashlib.sha256(named.encode()).hexdigest())

if __name__ == "__main__":
    for project in sys.argv[1:] or counts:
        require(project in counts, "Select dense")
        check(project)
