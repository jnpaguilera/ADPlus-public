# ADPlus

**AD_ℝ implies AD⁺**

Author: J. P. Aguilera

> **Theorem (ZF).** If AD_ℝ holds, then every set of reals is Suslin and AD⁺ holds.

AD⁺ is a strengthening of the Axiom of Determinacy due to W. Hugh Woodin. It is open whether AD implies AD⁺. AD⁺ has three clauses: Dependent Choices for Reals, every set of reals is ∞-Borel, and Ordinal Determinacy (<Θ-determinacy). Woodin showed that if AD + Uniformization holds, then every set of reals is ∞-Borel. Clearly, DC_ℝ follows from Uniformization, and Uniformization follows from AD_ℝ. 

Moschovakis and Woodin proved under AD that if every set of reals is Suslin, then Ordinal Determinacy holds, and Becker and Woodin proved that this hypothesis follows from AD_ℝ + DC. Our main theorem is that AD_ℝ alone implies that every set of reals is Suslin. Therefore, AD_ℝ implies AD⁺.

The proof was obtained over a three-month period towards the end of 2026 with the use of AI. This repository is meant as a machine check, in Lean 4, that the result holds. A human-written manuscript with careful exposition and polished presentation is in preparation and will be made public as soon as it is ready. The formal proof follows the general plan of an earlier manuscript but replaces most of its arguments with ones that were easier to formalize, avoiding forcing in particular. Where comments in the Lean files mention "the manuscript" and its lemmas, they refer to that version, which is not public. The code is being released with all rights reserved for now (see the bottom of this README). A later release of both the manuscript and Lean code will eventually fall under a more permissive license.

The Lean code was written with the AI assistant Claude (Anthropic), under the author's direction. The sections from "What is proved" to "References" were written by Claude.

## What is proved

`ADPlus/MainTheorem.lean` contains three theorems.

- `mainStatement`: in every model of ZF + AD_ℝ, every set of reals is Suslin and AD⁺ holds. The
  models are arbitrary: they may be ill-founded or have nonstandard natural numbers.
- `suslinStatement`: moreover, every set of reals is κ-Suslin for some infinite cardinal κ < Θ.
- `zf_derives_main`: ZF formally derives the first-order sentence "AD_ℝ → (every set of reals is
  Suslin ∧ AD⁺)". The derivation is proved to exist, through the completeness theorem; it is not
  written out.

There is no `sorry`, no background theorem is taken as a hypothesis, and only the three standard
axioms of Lean are used. One of them, `Classical.choice`, belongs to Lean's own logic. It does not
provide any object of the models of ZF that the theorem is about.

That ZF + AD_ℝ is consistent is a separate matter and is not claimed.

## What to read

A proof checked by Lean is only as good as the statement. To judge the statement, read
`ADPlus/Internal.lean`, which defines all notions, and `ADPlus/Statement.lean`, which states the
theorem. The axioms of ZF are in `ADPlus/ZF.lean`; `zf_iff_explicit` in
`ADPlus/StatementChecks.lean` writes them out in ordinary form.

| Notion | Lean | Compared with the literature |
|---|---|---|
| Determinacy, AD_ℝ | `Determined`, `ADReal` | Equivalent to the usual definition with one strategy on all finite sequences. Proved: `determined_iff_textbook`, `adReal_iff_textbook` |
| <Θ-determinacy | `OrdinalDet` | Equivalent to the usual definition for nonzero ordinals onto which ℝ surjects. Proved: `ordinalDet_iff_textbook`. The ordinal 0 is excluded because no game on the empty set is determined: `not_determined_empty` |
| Suslin | `IsSuslin` | A set *T* of pairs of finite sequences is allowed where the usual definition has a tree. Equivalent; proved: `isSuslinAt_iff_tree` |
| DC_ℝ | `DCReal` | Stated for serial relations on nonempty sets of reals. Equivalent in ZF to the form for trees on ℝ; this was checked by hand, not in Lean |
| ∞-Borel | `IsInfBorel` | A set is ∞-Borel if it has a code, which is a wellfounded labelled tree of finite sequences of ordinals. Equivalent in ZF to the infinitary sentences used by Larson (Definition 8.1); this was checked by hand, not in Lean. His Theorem 8.7 gives further equivalent forms |
| AD⁺ | `ADPlusAxiom` | DC_ℝ, every set of reals is ∞-Borel, and <Θ-determinacy |

## Main steps of the proof

Each step is proved in an arbitrary model of ZF + AD_ℝ.

- AD, Uniformization and DC_ℝ.
- The theory of L(D,ℝ), Wadge degrees and a Coding Lemma.
- Solovay's normal measure on countable sets of reals.
- Every set of reals is ∞-Borel. This is a theorem of Woodin; the proof here uses no forcing.
- The cut of a definability class has cofinality ω.
- A bound on the ranks of wellfounded relations, and the game that produces Suslin representations.
- Determinacy of games on ordinals below Θ.

## Layout

| Path | Purpose |
|---|---|
| `ADPlus/` | Definitions and proofs |
| `ADPlus.lean` | Root file; imports every file in `ADPlus/` |
| `scripts/check.sh` | Runs all verification checks |
| `scripts/CheckAxioms.lean` | Finds incomplete proofs and unauthorized axioms |
| `scripts/kernel_check.sh` | Checks the main theorems again with two independent kernels |
| `scripts/statement.sha256` | Fingerprints of the files that state the main theorem |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | Build settings and pinned versions |
| `.github/workflows/` | Runs the checks on GitHub |
| `LICENSES/` | License of the adapted third-party code |

## Building

Install [Lean](https://lean-lang.org/install/), then run in this folder:

```bash
lake exe cache get              # download prebuilt Mathlib files
LAKE_NO_CACHE=1 lake build      # compile the project
```

The first build also compiles the parts of Foundation that the project uses. Depending on the
machine it takes from some minutes to more than an hour. `LAKE_NO_CACHE=1` makes Lean compile
Foundation from its source code instead of looking for a prebuilt copy to download.

## Verification checks

```bash
LAKE_NO_CACHE=1 bash scripts/check.sh
```

The checks fail if:

1. a file in `ADPlus/` is not imported by `ADPlus.lean`, and so would not be compiled;
2. a file that determines what the main theorem says differs from the recorded version;
3. a library is not at the version pinned in `lake-manifest.json`, or one of its source files was
   edited or added;
4. the project does not compile, or a proof uses `sorry`;
5. any declaration depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`;
6. the main theorems, with everything they depend on, are not accepted by two separate proof
   checkers that start from an empty environment, or the option that switches off proof checking
   occurs in the project.

No check can tell whether the definitions mean what they should. That needs a human reader.

## Pinned versions

| What | Version |
|---|---|
| Lean | v4.37.0 |
| [Mathlib](https://github.com/leanprover-community/mathlib4) | v4.37.0 |
| [Foundation](https://github.com/FormalizedFormalLogic/Foundation) | commit `551b8952f7be7e6abb31ff3bcde462cd7fef871f` |

Mathlib provides first-order formulas and their truth in a structure. Foundation, by Shogo Saitou,
Mashū Noguchi and contributors, provides set theory inside models of ZF and the completeness theorem.

## References

- Paul B. Larson, *Extensions of the Axiom of Determinacy*, University Lecture Series 78, American
  Mathematical Society, 2023. Theorem numbers in this repository follow a PDF version of the book
  from July 2023; the printed edition may number them differently.
- Thomas Jech, *Set Theory*, third millennium edition, Springer, 2003.

## Copyright

Copyright © 2026 J. P. Aguilera. All rights reserved.

This does not apply to the parts of `ADPlus/KDefinability.lean` that are adapted from the Foundation
library. They are licensed under the Apache License 2.0; the file says what was adapted, and the
license is in `LICENSES/Apache-2.0.txt`. Mathlib and Foundation themselves are not part of this
repository. Lean downloads them, and they come with their own licenses.
