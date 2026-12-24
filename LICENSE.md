# License

Copyright (c) 2026 Vico Bonfioli.

This repository is released under two licences, by kind of content.

1. **Code: Apache License 2.0** (SPDX `Apache-2.0`). This covers the Lean 4 sources (`lean/`, including the five modules of
   `lean/LRSpectrumFull/` copied unchanged from the archive repository, see `lean/VENDORED.md`), the Rust sources
   (`code/**/*.rs`), the continuous-integration workflow (`.github/`) and the shell and Python scripts (`scripts/`).
   Full text: https://www.apache.org/licenses/LICENSE-2.0

2. **Paper and text: Creative Commons Attribution 4.0 International** (SPDX `CC-BY-4.0`). This covers the paper
   (`paper/`), this README and the other `.md` files, `CHANGES.txt`, `CITATION.cff`, `.zenodo.json` and the program outputs
   in `code/**/results/`. Full text: https://creativecommons.org/licenses/by/4.0/legalcode

Third-party material is not included. The Lean sources depend on Mathlib (Apache-2.0), which is obtained by `lake`
according to `lean/lake-manifest.json` and is not part of this repository.
