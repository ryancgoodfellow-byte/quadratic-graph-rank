"""Rebuild each article separately. Compare page content, allowing different PDF IDs."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import subprocess as sp
import sys

root = Path(__file__).resolve().parents[1]
os.environ.update(SOURCE_DATE_EPOCH="1798329600", OPENBLAS_NUM_THREADS="1")
if "0.17.0" not in sp.check_output(["tectonic","--version"],text=True):
    raise SystemExit("Use Tectonic 0.17.0")
def content(pdf):
    return sp.check_output(["pdftotext","-layout",pdf,"-"])
def raster(pdf):
    return sp.check_output(["pdftoppm","-r","84","-gray",pdf])
for directory in sorted((root/"papers").glob("0?-*")):
    main, = [p for p in (directory/"manuscript").glob("*.tex") if "-refs" not in p.stem]
    with TemporaryDirectory() as folder:
        cmd = ["tectonic","--untrusted","--keep-logs","--outdir",folder]
        if "--offline" in sys.argv:
            cmd.append("--only-cached")
        sp.run(cmd+[main.name],cwd=main.parent,check=True)
        pdf = Path(folder)/(main.stem+".pdf")
        log = pdf.with_suffix(".log").read_text(errors="replace")
        issues = [s for s in log.splitlines() if re.search(
            r"LaTeX Warning:|Overfull \\[hv]box|Missing character:|multiply defined|^!",s)]
        if issues:
            raise SystemExit("\n".join(issues))
        original = directory/"paper.pdf"
        if "--write" in sys.argv:
            original.write_bytes(pdf.read_bytes())
        if content(original)!=content(pdf) or raster(original)!=raster(pdf):
            raise SystemExit("PDF differs from source in "+directory.name)
        print(directory.name,"layout text and all 84 dpi greyscale pages match",flush=True)
