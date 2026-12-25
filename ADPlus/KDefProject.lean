import ADPlus.JumpSequence
import ADPlus.Hierarchy
import ADPlus.KDefLibrary

/-!
# Definability from parameters: the operations of this project

Instances for the tactic `kdefinability`, for the operations and relations defined in this project.
All of them are definable without parameters.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] {K : Set M} {k : ℕ}

/-- Definability from parameters in `K` implies definability from arbitrary parameters. -/
lemma KDef.definable {P : (Fin k → M) → Prop} (h : KDef K P) : (ℒₛₑₜ).Definable P := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨Rew.rewriteMap (Subtype.val : K → M) ▹ φ, fun v => by
    rw [← hφ]; simp [Semiformula.eval_rewriteMap]⟩

variable [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Constructibility -/

instance : KFun₂ K (sndOp : M → M → M) := .of_defined sndOp.defined
instance : KFun₂ K (liftOp : M → M → M) := .of_defined liftOp.defined
instance : KFun₂ K (memOp : M → M → M) := .of_defined memOp.defined
instance : KDef₃ K (IsOp : M → M → M → Prop) := .of_defined IsOp.defined
instance : KFun₁ K (step : M → M) := .of_defined step.defined
instance : KFun₁ K (cum : M → M) := .of_defined cum_defined

/-! ### Reals, coding and continuous functions -/

lemma KElem.zero : KElem K (0 : M) := by rw [zero_def]; exact .empty

lemma KElem.one : KElem K (1 : M) := by
  rw [show (1 : M) = SetTheory.succ 0 from rfl]; exact .fun₁ .zero

lemma KElem.two : KElem K (2 : M) := by
  rw [show (2 : M) = SetTheory.succ 1 from rfl]; exact .fun₁ .one

attribute [aesop 4 (rule_sets := [KDefinability]) safe] KElem.zero KElem.one KElem.two

instance : KFun₂ K (compose : M → M → M) := by
  refine KFun.of_mem ?_
  have : KDef₃ K fun p R S : M => ∃ x y w, ⟨x, y⟩ₖ ∈ R ∧ ⟨y, w⟩ₖ ∈ S ∧ p = ⟨x, w⟩ₖ :=
      by kdefinability
  exact this.of_iff fun v => mem_compose_iff

instance : KFun₃ K (nth : M → M → M → M) := by unfold nth; kdefinability

instance : KFun₂ K (tag : M → M → M) := by unfold tag; kdefinability

instance : KFun₁ K (finSeq : M → M) := by
  refine KFun.of_mem ?_
  have : KDef₂ K fun s X : M => ∃ n ∈ (ω : M), s ∈ X ^ n := by kdefinability
  exact this.of_iff fun v => mem_finSeq_iff

instance : KFun₃ K (rpair : M → M → M → M) := by
  refine KFun.of_mem ?_
  have : KDef₄ K fun p j a b : M => p ∈ (ω : M) ×ˢ (ω : M) ∧
      ((∃ k ∈ (ω : M), p = ⟨(j ‘ 0) ‘ k, a ‘ k⟩ₖ) ∨ (∃ k ∈ (ω : M), p = ⟨(j ‘ 1) ‘ k, b ‘ k⟩ₖ) ∨
        ∃ m, p = ⟨m, 0⟩ₖ ∧ ∀ k ∈ (ω : M), m ≠ (j ‘ 0) ‘ k ∧ m ≠ (j ‘ 1) ‘ k) := by kdefinability
  exact this.of_iff fun v => mem_rpair_iff

lemma KElem.modSet : KElem K (modSet : M) := by unfold ADPlus.modSet; kdefinability

attribute [aesop 4 (rule_sets := [KDefinability]) safe] KElem.modSet

instance : KDef₃ K (Forces : M → M → M → Prop) := by unfold Forces; kdefinability

instance : KFun₂ K (pre : M → M → M) := by
  refine KFun.of_mem ?_
  have : KDef₃ K fun x S C : M => x ∈ (ω : M) ^ (ω : M) ∧
      ∃ y ∈ (ω : M) ^ (ω : M), Forces S x y ∧ y ∈ C := by kdefinability
  exact this.of_iff fun v => mem_pre_iff

instance : KFun₃ K (subsetOf : M → M → M → M) := by
  refine KFun.of_mem ?_
  have : KDef₄ K fun a e A r : M => a ∈ A ∧ ∃ u ∈ (ω : M), ⟨u, a⟩ₖ ∈ e ∧ r ‘ u = 1 :=
      by kdefinability
  exact this.of_iff fun v => mem_subsetOf_iff

instance : KFun₃ K (cpre : M → M → M → M) := by unfold cpre; kdefinability

instance : KFun₃ K (diag : M → M → M → M) := by
  refine KFun.of_mem ?_
  have : KDef₄ K fun x j e C : M => x ∈ (ω : M) ^ (ω : M) ∧
      ((tag j x = 0 ∧ x ∉ cpre e (nth j x 1) C) ∨
        (tag j x = 1 ∧ x ∉ cpre e (nth j x 1) (((ω : M) ^ (ω : M)) \ C))) := by
    refine .and ?_ (.or (.and ?_ ?_) (.and ?_ ?_)) <;> kdefinability
  exact this.of_iff fun v => mem_diag_iff

instance : KFun₃ K (joinSet : M → M → M → M) := by
  refine KFun.of_mem ?_
  have : KDef₄ K fun x j π f : M => x ∈ (ω : M) ^ (ω : M) ∧
      π ‘ (nth j x 0) ∈ domain f ∧ nth j x 1 ∈ f ‘ (π ‘ (nth j x 0)) := by
    refine .and ?_ (.and ?_ ?_) <;> kdefinability
  exact this.of_iff fun v => mem_joinSet_iff

end ADPlus
