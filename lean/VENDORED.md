# Modules copied from the archive repository

Five modules are copied **byte for byte** from the public repository `lonely-runner-np-complete`
(https://github.com/ElVec1o/lonely-runner-np-complete, tag `v1.4.3`, directory `lean/LRSpectrumFull/`; archive version 1.4.3,
version DOI 10.5281/zenodo.25602685, concept DOI 10.5281/zenodo.25525017). They are licensed under Apache-2.0 as in the
archive (see `../LICENSE.md`). They keep their module names and sit at the same path as in the archive, because `lake` resolves
`import LRSpectrumFull.LonelyNP` through the library `LRSpectrumFull`; the seven modules of this repository are in the
subfolder `LRSpectrumFull/ShiftedHardness/`.

| Module | Lines | SHA-256 |
|---|---|---|
| `LRSpectrumFull/LonelyNP.lean` | 2149 | `7d975d6f8caa64f2ea8eaef06b784d813744c89a1d3b8317345459a943d355c3` |
| `LRSpectrumFull/LonelyNPSharp.lean` | 1713 | `2b701c5fc909b27fa2e377b58e219a07c87ee99d4986e8b06923af04508e74b6` |
| `LRSpectrumFull/LonelyNPWindow.lean` | 306 | `4212bb24e62d68d516fec5cca080090cadccbc95ff99a5f98c8fda1067d89703` |
| `LRSpectrumFull/LonelyNPRegime.lean` | 1311 | `f38103297e9b3e051f222487ee6b824b7541693cd6a60230a7b8f9f0660414de` |
| `LRSpectrumFull/LonelyNPPin.lean` | 1229 | `e83af91c04aa4f199c494ae518edafc4101fdf08b0061b59bcdbf633c3f349c2` |

Total 6708 lines. The same five files have the same hashes in the archive tags `v1.2.1`, `v1.3.0` and `v1.4.3`.
The file `VENDORED.sha256` lists the hashes in `sha256sum` format; the continuous-integration workflow checks them.

Why these five: `LonelyNPPin` imports `LonelyNP`, `LonelyNPWindow` and `LonelyNPRegime`; `LonelyNPRegime` imports `LonelyNP`
and `LonelyNPSharp`; `LonelyNPWindow` and `LonelyNPSharp` import `LonelyNP`; `LonelyNP` imports Mathlib only. The seven modules of
this repository import `LonelyNP`, `LonelyNPRegime` and `LonelyNPPin` directly. Nothing else of the archive is needed.

Why copied and not required as a package: the archive is a Lake package of 88 modules named `LRSpectrumFull`, the same library
name under which the seven files of this repository import their dependencies (`LRSpectrumFull.ShiftedHardness.*`); two
libraries with the same root cannot both be resolved by `lake`, and a `require` would not let this repository add modules
below that root. Copying the five modules keeps the module names, needs no change to any `import` line and builds
12 modules instead of 88.
