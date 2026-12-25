import ADPlus.ZF
import ADPlus.Internal

/-!
# The main statement

`MainStatement` is the statement of the main theorem. It is a definition; the proof is
`mainStatement` in `MainTheorem.lean`. `README.md` explains how the definitions compare with the
literature.
-/

open FirstOrder Language

universe u

namespace ADPlus

variable (M : Type u) [setLang.Structure M]

/-- `AD_ℝ`: every game of length `ω` with real moves is determined. -/
def ADReal : Prop := ∀ R : M, IsReals R → ∀ A, (∀ p, p ε A → IsPlay p R) → Determined R A

/-- `DC_ℝ`: every serial relation `E` on a nonempty set `X` of reals has an infinite chain. -/
def DCReal : Prop :=
  ∀ R X E : M, IsReals R → Sub X R → (∃ x, x ε X) → (∀ x, x ε X → ∃ y, y ε X ∧ App E x y) →
    ∃ w f, IsOmega w ∧ IsFunc f w X ∧
      ∀ n s x y, n ε w → IsSucc s n → App f n x → App f s y → App E x y

/-- `<Θ`-determinacy: for each nonzero ordinal `γ` onto which the reals surject, each continuous
`h : γ^ω → ω^ω` and each set `B` of reals, the game on `γ` with payoff `h⁻¹(B)` is determined. -/
def OrdinalDet : Prop :=
  ∀ R γ S h B A : M, IsReals R → IsOrd γ → (∃ a, a ε γ) → (∃ g, IsSurj g R γ) →
    (∀ p, p ε S ↔ IsPlay p γ) → IsFunc h S R → IsCont h S → Sub B R →
    (∀ p, p ε A ↔ p ε S ∧ ∃ x, App h p x ∧ x ε B) → Determined γ A

/-- `AD⁺`: `DC_ℝ`, every set of reals is `∞`-Borel, and `<Θ`-determinacy. -/
def ADPlusAxiom : Prop :=
  DCReal M ∧ (∀ R A : M, IsReals R → Sub A R → IsInfBorel R A) ∧ OrdinalDet M

/-- Every set of reals is Suslin. -/
def AllSuslin : Prop := ∀ R A : M, IsReals R → Sub A R → IsSuslin R A

/-- Every set of reals is `κ`-Suslin for some infinite cardinal `κ < Θ`. -/
def AllSuslinBelowTheta : Prop := ∀ R A : M, IsReals R → Sub A R → IsSuslinBelowTheta R A

/-- The stronger intermediate statement from Section 7 of the manuscript (proved as
`suslinStatement` in `MainTheorem.lean`). -/
def SuslinStatement : Prop :=
  ∀ (M : Type u) [setLang.Structure M] [Nonempty M], M ⊨ ZF → ADReal M → AllSuslinBelowTheta M

/-- **The main statement** (proved as `mainStatement` in `MainTheorem.lean`). In every
model of ZF satisfying `AD_ℝ`, every set of reals is Suslin and `AD⁺` holds. -/
def MainStatement : Prop :=
  ∀ (M : Type u) [setLang.Structure M] [Nonempty M],
    M ⊨ ZF → ADReal M → AllSuslin M ∧ ADPlusAxiom M

theorem AllSuslinBelowTheta.allSuslin {M : Type u} [setLang.Structure M]
    (h : AllSuslinBelowTheta M) : AllSuslin M := fun R A hR hA =>
  let ⟨κ, hκ, _, hs⟩ := h R A hR hA
  ⟨κ, hκ, hs⟩

end ADPlus
