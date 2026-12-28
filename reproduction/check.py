"""Check a clean source snapshot with Python 3.10 or newer."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess as sp
import sys

root = Path(__file__).resolve().parents[1]
os.chdir(root)
os.environ["OPENBLAS_NUM_THREADS"]="1"
def need(value, context):
    if not value:
        raise SystemExit(f"Check failed for {context}")
papers = sorted(Path("papers").glob("0?-*"))
need(len(papers)==1,"article count")
for name in ["CITATION.cff","README.md","CHANGELOG.md","LICENSE","AI-DISCLOSURE.md",
             "RESEARCH-METHODOLOGY.md","VERIFICATION.md","CONTRIBUTING.md","lean/README.md",
             "reproduction/README.md","reproduction/lean.py","reproduction/papers.py"]:
    need(Path(name).stat().st_size,name)
meta=json.loads(Path("CITATION.cff").read_text())
need(meta["cff-version"]=="1.2.0" and meta["version"] in Path("CHANGELOG.md").read_text(),"version")
email = "Ryan.goodfellow@mail.mcgill.ca"
need(meta["authors"] == [{"given-names":"Ryan", "family-names":"Goodfellow", "email":email}],
     "citation byline")
licence = Path("LICENSE").read_text()
for filename, digest in {
    "Apache-2.0.txt":"074e6e32c86a4c0ef8b3ed25b721ca23aca83df277cd88106ef7177c354615ff",
    "CC-BY-4.0.txt":"d557539df68e771cc1eedcc91d13f70fca930e508d11eedcafa4b15db49e3744",
}.items():
    terms = Path("LICENSES")/filename
    need(terms.as_posix() in licence and hashlib.sha256(terms.read_bytes()).hexdigest()==digest,
         terms)
for p in papers:
    for name in ["README.md","limitations.md","prior-art.md","verification.md"]:
        need((p/name).stat().st_size,name)
    need((p/"paper.pdf").read_bytes().startswith(b"%PDF-"),p)
    main, = [f for f in (p/"manuscript").glob("*.tex") if "-refs" not in f.name]
    body=main.read_text()
    need(re.findall(r"\\author\{([^}]+)\}",body)==["Ryan Goodfellow"]
         and "pdfauthor={Ryan Goodfellow}" in body and email in body
         and r"\href{https://creativecommons.org/licenses/by/4.0/}{CC BY 4.0}" in body,main)
    refs=(main.parent/(main.stem+"-refs.tex")).read_text()
    need(main.stem+"-refs" in body,main)
    body=body.replace(r"\newcommand{\cit}[2]{\cite[#2]{#1}}","")
    keys=re.findall(r"\\bibitem\{([^}]+)\}",refs)
    cited=set()
    for group in re.findall(r"\\cit(?:e|et|ep)?(?:\[[^\]]+\])?\{([^}]+)\}",body+refs):
        cited.update(group.split(","))
    need(keys and len(keys)==len(set(keys)) and cited==set(keys),(main,cited^set(keys)))
    labels=re.findall(r"\\label\{([^}]+)\}",body)
    missing=set(re.findall(r"\\(?:eqref|ref)\{([^}]+)\}",body))-set(labels)
    need(not missing and len(labels)==len(set(labels)),(main,missing))
for p in [*Path(".").glob("*.md"),*Path("papers").rglob("*.md"),
          *Path("lean").glob("*.md"),*Path("reproduction").glob("*.md"),*Path("examples").glob("*.md")]:
    for link in re.findall(r"\]\(([^)]+)\)",p.read_text()):
        if link.startswith(("https://","http://","#")):
            continue
        dest=(p.parent/link.split("#")[0]).resolve()
        need(dest.is_relative_to(root) and dest.exists(),(p,link))
for project in ["dense"]:
    folder=Path("lean")/project
    for line in (folder/"SOURCE.sha256").read_text().splitlines():
        digest,filename=line.split("  ",1)
        data=(folder/filename).read_bytes()
        need(hashlib.sha256(data).hexdigest()==digest,filename)
        need(not re.search(rb"\b(sorry|admit|axiom|native_decide|implemented_by|extern)\b",data),filename)
for p in sorted(Path("examples").glob("*.py")):
    result=sp.check_output([sys.executable,"-I",p],text=True)
    if p.with_suffix(".txt").exists():
        need(result==p.with_suffix(".txt").read_text(),p)
    print(p.name,result.splitlines()[-1])
files=set()
for parent,dirs,filenames in os.walk("."):
    dirs[:]=[d for d in dirs if d not in {".git",".lake","__pycache__"}]
    for name in filenames:
        p=Path(parent)/name
        if p!=Path("SHA256SUMS") and name!=".DS_Store":
            files.add(p)
need(all(not p.is_symlink() for p in files),"symlinks")
manifest="".join(hashlib.sha256(p.read_bytes()).hexdigest()+"  "+str(p)+"\n" for p in sorted(files))
if "--refresh" in sys.argv:
    Path("SHA256SUMS").write_text(manifest)
need(manifest==Path("SHA256SUMS").read_text(),"release checksums or unexpected files")
print("Article sources, assets, examples, local links and checksums passed.")
