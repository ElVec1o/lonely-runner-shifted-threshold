/-!
Root module of the Lean project of this repository. It imports the last module of the chain; its imports are the
seven modules of `LRSpectrumFull/ShiftedHardness/` and, below them, the five modules copied unchanged from the archive
repository (see `VENDORED.md`). `lake build` of this module builds all twelve; the continuous-integration workflow
builds them one by one instead (`scripts/ci/build.sh`).
-/
import LRSpectrumFull.ShiftedHardness.ShiftCNFParams
