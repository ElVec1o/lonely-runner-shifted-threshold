/-!
Root module of the Lean project of this repository. It imports the last modules of the four chains: the seven modules of
`LRSpectrumFull/ShiftedHardness/` (version 1.0.x), the four modules of `LRSpectrumFull/ShiftedHardness2/` (two-sided gap), the
modules of `LRSpectrumFull/ShiftedNP/` (membership in NP, set-level correctness) and `LRSpectrumFull/CookSAT/` (3-SAT is
NPtm-hard), and, below them, the modules copied unchanged from the archive repository (see `VENDORED.md`). `lake build` of this
module builds all 74; the continuous-integration workflow builds them one target at a time instead (`scripts/ci/build.sh`).
-/
import LRSpectrumFull.ShiftedHardness.ShiftCNFParams
import LRSpectrumFull.ShiftedHardness2.ShiftTwoSided
import LRSpectrumFull.ShiftedNP.PolyRed4
import LRSpectrumFull.ShiftedNP.Final
import LRSpectrumFull.CookSAT.Hard
