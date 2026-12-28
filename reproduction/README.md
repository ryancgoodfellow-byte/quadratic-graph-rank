# Reproduction

Start in the unpacked root. Run these commands separately.

```sh
python3 reproduction/check.py
python3 reproduction/papers.py
python3 reproduction/lean.py dense
```

Use Python 3.10 or newer, Git, Tectonic 0.17.0, Poppler utilities (tested with 26.09.0) and Elan with Lean and Lake on PATH. A first build requires the public TeX bundle, Lean toolchain and Mathlib package cache. With a populated TeX cache use `python3 reproduction/papers.py --offline`. The PDF check compares layout text and greyscale pages rendered at 84 dpi. The external TeX bundle is not locked.

The [manifest](../lean/dense/lake-manifest.json) pins Mathlib and eight further packages. The verifier checks their revisions, uses one Lean and one BLAS thread, builds all local modules, audits named declarations and transitive dependencies and replays the project in Lean's kernel. A cached dependency remains a trusted input. See [results](../VERIFICATION.md).
