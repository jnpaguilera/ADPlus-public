import ADPlus.KDefinability
import ADPlus.Wadge

/-!
# Definability from parameters: the basic operations

The operations and relations of set theory used in this project are definable without parameters,
hence from parameters in any class `K`. For those of the Foundation library this follows from its
explicit formulas; for the others the definition is unfolded.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {K : Set M} {k : ℕ}

/-- A function is definable if membership in its values is. -/
lemma KFun.of_mem {f : (Fin k → M) → M} (h : KDef K fun v : Fin (k + 1) → M => v 0 ∈ f (v ·.succ)) :
    KFun K f := by
  have : KDef K fun v : Fin (k + 1) → M => ∀ x, x ∈ v 0 ↔ x ∈ f (v ·.succ) := by
    refine .all (.iff ?_ ?_)
    · exact KDef₂.comp (P := (Membership.mem : M → M → Prop)) (KFun.projection 1)
        (KFun.projection 0)
    · exact (h.retraction (n := k + 2) (0 :> fun i => i.succ.succ)).of_iff fun v => by simp
  exact this.of_iff fun v => mem_ext_iff

instance : KFun₁ K (domain : M → M) :=
  .of_defined domain.defined

instance : KFun₁ K (range : M → M) :=
  .of_defined range.defined

instance : KFun₁ K (identity : M → M) :=
  .of_defined identity.defined

instance : KFun₁ K (sInter : M → M) :=
  .of_defined sInter.defined

instance : KFun₁ K (kpair.π₁ : M → M) :=
  .of_defined kpair.π₁.defined

instance : KFun₁ K (kpair.π₂ : M → M) :=
  .of_defined kpair.π₂.defined

instance : KFun₁ K (succ : M → M) :=
  .of_defined succ.defined

instance : KFun₁ K (Singleton.singleton : M → M) :=
  .of_defined singleton.defined

instance : KFun₁ K (sUnion : M → M) :=
  .of_defined sUnion.defined

instance : KFun₁ K (power : M → M) :=
  .of_defined power.defined

instance : KFun₁ K (TransitiveClosure.transClosure : M → M) :=
  .of_defined TransitiveClosure.transClosure.defined

instance : KFun₁ K (lh : M → M) :=
  .of_defined lh.defined

instance : KFun₂ K ((·^·) : M → M → M) :=
  .of_defined function.defined

instance : KFun₂ K (value : M → M → M) :=
  .of_defined value.defined

instance : KFun₂ K (restrict : M → M → M) :=
  .of_defined restrict.defined

instance : KFun₂ K (image : M → M → M) :=
  .of_defined image.defined

instance : KFun₂ K (Inter.inter : M → M → M) :=
  .of_defined inter.defined

instance : KFun₂ K (SDiff.sdiff : M → M → M) :=
  .of_defined sdiff.defined

instance : KFun₂ K (kpair : M → M → M) :=
  .of_defined kpair.defined

instance : KFun₂ K (prod : M → M → M) :=
  .of_defined prod.defined

instance : KFun₂ K (doubleton : M → M → M) :=
  .of_defined doubleton.defined

instance : KFun₂ K (Union.union : M → M → M) :=
  .of_defined union.defined

instance : KFun₂ K (insert : M → M → M) :=
  .of_defined insert.defined

instance : KDef₁ K (IsFunction : M → Prop) :=
  .of_defined IsFunction.defined

instance : KDef₁ K (Injective : M → Prop) :=
  .of_defined Injective.defined

instance : KDef₁ K (IsTransitive : M → Prop) :=
  .of_defined IsTransitive.defined

instance : KDef₁ K (IsOrdinal : M → Prop) :=
  .of_defined IsOrdinal.defined

instance : KDef₁ K (SetTheory.IsInductive : M → Prop) :=
  .of_defined SetTheory.IsInductive.defined

instance : KDef₁ K (IsEmpty : M → Prop) :=
  .of_defined IsEmpty.defined

instance : KDef₁ K (IsNonempty : M → Prop) :=
  .of_defined IsNonempty.defined_isNonempty

instance : KDef₁ K (Seq : M → Prop) :=
  .of_defined seq.defined

instance : KDef₂ K (CardLE : M → M → Prop) :=
  .of_defined CardLE.defined

instance : KDef₂ K (CardLT : M → M → Prop) :=
  .of_defined CardLT.defined

instance : KDef₂ K (CardEQ : M → M → Prop) :=
  .of_defined CardEQ.defined

instance : KDef₂ K (Subset : M → M → Prop) :=
  .of_defined Subset.defined_isSubsetOf

instance : KDef₂ K (SSubset : M → M → Prop) :=
  .of_defined SSubset.defined

lemma KElem.omega : KElem K (ω : M) := ⟨.of_defined ω.defined⟩

lemma KElem.empty : KElem K (∅ : M) := ⟨by
  have : KDef₁ K fun x : M => ∀ y, y ∉ x := by kdefinability
  exact this.of_iff fun v => ⟨fun h y => by simp [show v 0 = ∅ from h],
    fun h => by ext y; simpa using h y⟩⟩

attribute [aesop 5 (rule_sets := [KDefinability]) safe] KElem.omega KElem.empty

end ADPlus
