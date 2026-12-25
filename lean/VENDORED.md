# Modules copied from the archive repository

Sixty-two modules are copied **byte for byte** from the public repository `lonely-runner-np-complete`
(https://github.com/ElVec1o/lonely-runner-np-complete, tag `v1.4.3`, directory `lean/LRSpectrumFull/`; archive version 1.4.3,
version DOI 10.5281/zenodo.25602685, concept DOI 10.5281/zenodo.25525017). They are licensed under Apache-2.0 as in the
archive (see `../LICENSE.md`). They keep their module names and sit at the same path as in the archive, because `lake` resolves
`import LRSpectrumFull.LonelyNP` through the library `LRSpectrumFull`; the modules of this repository are in the subfolders
`LRSpectrumFull/ShiftedHardness/` (seven, version 1.0.x), `LRSpectrumFull/ShiftedHardness2/` (four, two-sided gap),
`LRSpectrumFull/ShiftedNP/` (twenty-one: nine of version 1.1.0, `PolyRed5` to `PolyRed15` and `Complete` of version 1.2.0) and `LRSpectrumFull/CookSAT/` (three).

Version 1.0.x of this repository copied the first five modules of the table (6708 lines). Version 1.1.0 copies 46 more, which
are the transitive imports of `ShiftedNP.*` and `CookSAT.*` (the polynomial-time function algebra `PT`, its compilation to
stack machines and to Mathlib's `Turing.TM2`, the complexity classes `NPtm` and `PolyRed`, and the Karp chain). Version 1.2.0 copies 11 more (`CxGap*`, `LonelyNPGap*`, `LonelyNPWide`), the transitive imports of `ShiftedNP/PolyRed5` to
`PolyRed15` (6184 lines). Together the 62
modules have 26448 lines. They were verified identical to the tag `v1.4.3` of the archive (the eleven added in 1.2.0 by SHA-256 of the file in the tag) and to the author's development tree
at the time of copying. The file `VENDORED.sha256` lists the hashes in `sha256sum` format; the continuous-integration workflow
checks them.

| Module file | Lines | SHA-256 |
|---|---|---|
| `LRSpectrumFull/LonelyNP.lean` | 2149 | `7d975d6f8caa64f2ea8eaef06b784d813744c89a1d3b8317345459a943d355c3` |
| `LRSpectrumFull/LonelyNPSharp.lean` | 1713 | `2b701c5fc909b27fa2e377b58e219a07c87ee99d4986e8b06923af04508e74b6` |
| `LRSpectrumFull/LonelyNPWindow.lean` | 306 | `4212bb24e62d68d516fec5cca080090cadccbc95ff99a5f98c8fda1067d89703` |
| `LRSpectrumFull/LonelyNPRegime.lean` | 1311 | `f38103297e9b3e051f222487ee6b824b7541693cd6a60230a7b8f9f0660414de` |
| `LRSpectrumFull/LonelyNPPin.lean` | 1229 | `e83af91c04aa4f199c494ae518edafc4101fdf08b0061b59bcdbf633c3f349c2` |
| `LRSpectrumFull/CLComplete.lean` | 198 | `5671406ae6cd4d89ce88bfc46b0d1b9fd3fc70243343512bf29648d7394cd40f` |
| `LRSpectrumFull/CLComplete2.lean` | 243 | `d883970a243b987711917a92851b43a23ef133f943213cbf9e69b769c3471a64` |
| `LRSpectrumFull/CLDefs.lean` | 179 | `2ffff1551bd14222d7b1eddf14a170369e344c5583fcd0bb68639b196e4b7a92` |
| `LRSpectrumFull/CLInst.lean` | 322 | `5fb2ea76b5ceb39cd08a22baae78aab2338a7e3c2ea19a5647452f31d4e44e38` |
| `LRSpectrumFull/CLPTime.lean` | 320 | `a67c554b54420a0b19e484d63f7cac8aad2393c1b44868d1c2767ed80c08630e` |
| `LRSpectrumFull/CLSound.lean` | 331 | `85e9845c3c8001075f5e4b9d250d83ea216b8ea12c882ad3263429bae5dd488f` |
| `LRSpectrumFull/CLSound2.lean` | 226 | `5905a36b5d16f0e97139a06340f95a67e8241cf359c4d07ba72cca45ec30dd5b` |
| `LRSpectrumFull/CLStep.lean` | 427 | `316453c7ef969cd91ca8803f60392d4486547d2174a96e8d16ea11bebf8d3dc6` |
| `LRSpectrumFull/CxBSM.lean` | 368 | `fe1dbe7505bf6bb6f9df45ca084fb12b80d5ef9344cc154b807d491e793e2da2` |
| `LRSpectrumFull/CxBSM2.lean` | 345 | `4093c15f521f85d994ce392f3f4548b065eacd73614a75f537e28984d10e8d2f` |
| `LRSpectrumFull/CxBSM3.lean` | 321 | `a9ce6fb4441bcd336647e4ccd546c4f71a265693df25b09294eed79e7ca60e01` |
| `LRSpectrumFull/CxBSM3b.lean` | 447 | `6c939099151c50579d1c0d67c43d723f916c7b06ef4dacfe84be1aefb572e5bc` |
| `LRSpectrumFull/CxBSM3c.lean` | 400 | `7d33e23c3b6a4f805008d9d8eaf22cab1cfd9e52808ae7ca68cb61dcfd2f6aed` |
| `LRSpectrumFull/CxBSM4.lean` | 357 | `05e688fbae02dc78de1dd43b4c133cef8d56cdac900461297d38c273a6c601b7` |
| `LRSpectrumFull/CxBSM4b.lean` | 140 | `f706d6405df4c8ca996cd8f7b9c4bbd90f0c845eb2a8e8e3ac8fd971c698d452` |
| `LRSpectrumFull/CxBSM5.lean` | 261 | `b57dbae5d3d44679891b62c13189161d4cad03de5c07d81c5311a009aa94c6ec` |
| `LRSpectrumFull/CxBSM5b.lean` | 213 | `8f0fa176cdf559d028da08afa054528945172e369a710aefc54295fd3778d908` |
| `LRSpectrumFull/CxBSM5c.lean` | 207 | `32271ce95fbdd815a6802d3aebce59f64c62de4c3d4e8d9438fb5f46188d1020` |
| `LRSpectrumFull/CxBSM5d.lean` | 315 | `b3cfc738f5c14304f4790c1554a7f3e5f73071ef66161e6e4b8f293af02273f9` |
| `LRSpectrumFull/CxBSM5e.lean` | 161 | `33f4ee8a048803cd7d819614e3617aa9c107c48f8dd1d8a8f8365cf6b6f0d627` |
| `LRSpectrumFull/CxBSM6.lean` | 233 | `17bf847f0c31c0db16397edc1a774657efe03bc5011f887f5db068451245e00b` |
| `LRSpectrumFull/CxBSM7.lean` | 372 | `aac61e7b247887b5dbb1d80617bcc9bc8d927cb1c145f3e54375ce47501c50e1` |
| `LRSpectrumFull/CxBSM7b.lean` | 294 | `bde81cc02877c166f186b0aab5507c9da49a5da5d2a51d8158318ae739644a5b` |
| `LRSpectrumFull/CxBSM7c.lean` | 355 | `b19f566c523366f4d190cbc542580e45d24342e7d2c7550cbe96c170033b2d9f` |
| `LRSpectrumFull/CxBSM8.lean` | 148 | `ff9e2cf5f871a5691b0b6fad03a8f594d7063d6a12d2eed016871cafe3970564` |
| `LRSpectrumFull/CxBSM8b.lean` | 241 | `92cb40e92c30123263a021f9c7d261764b6c76534da486ba360aad41b6407338` |
| `LRSpectrumFull/CxBSM8c.lean` | 299 | `d7925fe82aca9df655459855748813337e4af2cec4293a89ecce45f7eca9d5c7` |
| `LRSpectrumFull/CxBSM9.lean` | 121 | `dd726a9b9c2b1c59f8b9da087883c95ead6de552ebbe2cfc43c5958fc25764e7` |
| `LRSpectrumFull/CxCore.lean` | 975 | `ae8f2691b3ac0616a81de6a99c575a94e1b67b1690d4399c3d03718441906a14` |
| `LRSpectrumFull/CxCost.lean` | 309 | `454e01e39fb77d806c505783430397fc10600b78831a482d5f8c9bd0cbb31e79` |
| `LRSpectrumFull/CxLib.lean` | 249 | `56a6cbee9f439b1c31cf5b90f34bc74cb93a36d6be875d6bdf469f079a10c56d` |
| `LRSpectrumFull/CxNP.lean` | 429 | `2a2f379f8b011de6a38775a87c93c1d8038f4741f9c7d00846e5e67d1f3121ef` |
| `LRSpectrumFull/CxRed.lean` | 713 | `41a5637853ba47ac82c0e61283ba985b5a15948e09a8d9083bef5907fba770f1` |
| `LRSpectrumFull/KarpCSP.lean` | 653 | `52ac496c939bb1e35a09d968ca0ad6ca84389f1adbcc8c032aea5f1ef19b7202` |
| `LRSpectrumFull/KarpSS.lean` | 163 | `76520428c087af0b1c59250211a560a4d18797920d1b086dfcecd6374495cb6b` |
| `LRSpectrumFull/KarpX1.lean` | 275 | `137aed7976f64d3a4b525d2808087089d045faa21bb1f5edb1c57b5c42d19874` |
| `LRSpectrumFull/NPComplete.lean` | 219 | `aa7669c982de9f25d3e04f782dcdfbc56783e8c0bb5d26a2156a752c7403f2a1` |
| `LRSpectrumFull/TM2P.lean` | 219 | `3c533938f6f53fe6260d748739f62a54fe84c2b856f81c2142c20899ee7c6ace` |
| `LRSpectrumFull/TM2Q.lean` | 372 | `f3137687ead9b7f9e35cd25f5e349e6f38f6e110dd5bc11b3074f3f1e1ba222a` |
| `LRSpectrumFull/TM2Qb.lean` | 169 | `872b09d80964cd517e1af6d8340b43fc5512f55e4ea23b0664ee8f00e4d4f8d8` |
| `LRSpectrumFull/TM2R.lean` | 261 | `ca7717fb0351fc256036b415e3873e5ce03d623358730a126db4ca4705433a11` |
| `LRSpectrumFull/TM2S.lean` | 242 | `183157969a013ca3568771fd4b97969dfe702c7562eb01133aa4d3ebe284d340` |
| `LRSpectrumFull/TM2T.lean` | 190 | `c82d086fe0b08c8dbc168343786f20b20f8e3b11ea02a70637c1192efa1b90e4` |
| `LRSpectrumFull/TM2U.lean` | 116 | `dab7218126f222bb701db9979e14a3aaee060725a05ffa8f517e458ccad22ee7` |
| `LRSpectrumFull/TM2V.lean` | 42 | `ea90096d329332656186ca90c0b89ba315ffa6acaee48ead51515b457a678935` |
| `LRSpectrumFull/TM2W.lean` | 116 | `cfb645efe055706dfa6f05d4c15f0327939d60ca991b45cd93cea314c16dd621` |
| `LRSpectrumFull/CxGap.lean` | 703 | `5c2061806778974ed335a6cf157ede614919691c111d215a4ed0f21fa81f00a7` |
| `LRSpectrumFull/CxGap2.lean` | 308 | `9004c6c9ae6dab285f84e26893babd2031607cbafd4a470c9e791d564a041adc` |
| `LRSpectrumFull/CxGap3.lean` | 615 | `fcd2e793f172c56827b428470707146e2bcaa7e817b917c547aa9c06ebeb4f4f` |
| `LRSpectrumFull/CxGap4.lean` | 388 | `629a820cfdec70c58a21cebd720745aed6dcc17c62f9bac86f2af3d62b1a96e0` |
| `LRSpectrumFull/CxGap5.lean` | 279 | `2abf6ce3bb506ffd52fba79b06123d0b2f2e18dcabc5aa74f2e1d7b5e1cec690` |
| `LRSpectrumFull/CxGap5b.lean` | 297 | `461a9db4e67f75990e4a30997771b68ea41d8b9e5946c8a3de66b44cdc9d9b21` |
| `LRSpectrumFull/CxGap5c.lean` | 208 | `67aea80a81bc2b5c9a73476585cba539bbb29c983a170ef43ae817ced03aa4f2` |
| `LRSpectrumFull/CxGap5d.lean` | 434 | `b3bedfd670fd325a8c83c8a6365c19f50682917b109c7495100ee096df73a0f3` |
| `LRSpectrumFull/LonelyNPGap.lean` | 1295 | `85ca84d73fb8f73c317fb20051e3e04f9334f5cbe4bbc96916a9a0ac9533e829` |
| `LRSpectrumFull/LonelyNPGap2.lean` | 1016 | `2c873072f421e5b3eab68730ce7318a078059c1f4cd0594f4a28bed571870aca` |
| `LRSpectrumFull/LonelyNPWide.lean` | 641 | `cc55d2a599bd5be2df01da6394623be85ae259a3ea50fcbc51231a5b51b364c4` |

Why these modules: the closure of the imports of the 16 modules of `ShiftedHardness2/`, `ShiftedNP/` and `CookSAT/` and of the
seven modules of `ShiftedHardness/`, computed by following the `import` lines transitively. Nothing else of the archive is needed;
the archive has 88 modules in all and this repository builds 97 (62 copied and 35 of its own).

Why copied and not required as a package: the archive is a Lake package of 88 modules named `LRSpectrumFull`, the same library
name under which the files of this repository import their dependencies (`LRSpectrumFull.ShiftedHardness.*` and so on); two
libraries with the same root cannot both be resolved by `lake`, and a `require` would not let this repository add modules
below that root. Copying the needed modules keeps the module names and needs no change to any `import` line.
