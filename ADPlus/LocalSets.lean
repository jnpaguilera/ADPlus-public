import ADPlus.UniformCodes
import ADPlus.DefinableAlgebra

/-!
# The sets of sequences used in the local step

For a sequence `h` of sets of reals `codeReal j h` is the real that codes it. The relation coded by
this real is the inclusion between the sets `h(i)`, so the real `wGen j (codeReal j h) r` consists
of the digits that are constant on some of the sets `cond h r k` (`mem_wGen_codeReal`).

The parameters `j`, `c`, `f`, `Y` are packed into one tuple `u = ⟨⟨j, c⟩, ⟨f, Y⟩⟩`. `denseSet u n t`
is the set of all `h ∈ Y ^ ω` for which `t` belongs to the `n`-th dense set chosen by `f` for the
code of `h`, and `truthSet u t` is the corresponding set for the second part of the decision code.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

lemma wRel_codeReal {j h : M} (hj : IsCoding j) : wRel j (codeReal j h) = incl h := by
  have hs := (codeReal_spec (h := h) hj).2.1
  ext z
  constructor
  · intro hz
    obtain ⟨i, hi, k, hk, rfl⟩ := mem_prod_iff.1 (mem_sep_iff.1 hz).1
    exact mem_incl_iff.2 ⟨⟨hi, hk⟩, (hs i hi k hk).1 (mem_wRel_iff.1 hz).2⟩
  · intro hz
    obtain ⟨i, hi, k, hk, rfl⟩ := mem_prod_iff.1 (mem_sep_iff.1 hz).1
    exact mem_wRel_iff.2 ⟨⟨hi, hk⟩, (hs i hi k hk).2 (mem_incl_iff.1 hz).2⟩

lemma mem_wGen_codeReal {j h r n m : M} (hj : IsCoding j) (hr : r ∈ (ω : M) ^ (ω : M)) :
    ⟨n, m⟩ₖ ∈ wGen j (codeReal j h) r ↔ (n ∈ (ω : M) ∧ m ∈ (ω : M)) ∧ ∃ k ∈ (ω : M),
        ∀ v ∈ cond h r k, v ‘ n = m := by
  have hs := (codeReal_spec (h := h) hj).2.2
  have ha := (acc_spec (R := incl h) (.inr hr : FinInf r)).1
  rw [mem_wGen_iff, wRel_codeReal hj, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  refine and_congr_right fun ⟨hn, hm⟩ => exists_congr fun k => and_congr_right fun hk => ?_
  exact hs _ (value_mem ha hk) n hn m hm

/-! ### Parameters -/

/-- The decision code chosen for the sequence `h`. -/
noncomputable def chosen (u h : M) : M := (kpair.π₁ (kpair.π₂ u))
    ‘ (codeReal (kpair.π₁ (kpair.π₁ u)) h)

instance chosen.kdefinable {K : Set M} : KFun₂ K (chosen : M → M → M) :=
    by unfold chosen; kdefinability

/-- `h ∈ Y ^ ω`, and `t` belongs to the `n`-th dense set chosen for `h`. -/
def InDenseSet (h u n t : M) : Prop := h ∈ (kpair.π₂ (kpair.π₂ u)) ^ (ω : M) ∧
  InDense (kpair.π₁ (kpair.π₁ u)) (kpair.π₂ (kpair.π₁ u)) (chosen u h) n t

instance InDenseSet.kdefinable {K : Set M} : KDef₄ K (InDenseSet : M → M → M → M → Prop) := by
  unfold InDenseSet; kdefinability

instance InDenseSet.definable : ℒₛₑₜ-relation₄[M] InDenseSet := KDef.definable (K := (∅ : Set M))
    inferInstance

/-- `h ∈ Y ^ ω`, and `t` belongs to the set of deciding sequences chosen for `h`. -/
def InTruthSet (h u t : M) : Prop := h ∈ (kpair.π₂ (kpair.π₂ u)) ^ (ω : M) ∧
  InTrue (kpair.π₁ (kpair.π₁ u)) (kpair.π₂ (kpair.π₁ u)) (chosen u h) t

instance InTruthSet.kdefinable {K : Set M} : KDef₃ K (InTruthSet : M → M → M → Prop) := by
  unfold InTruthSet; kdefinability

instance InTruthSet.definable : ℒₛₑₜ-relation₃[M] InTruthSet := KDef.definable (K := (∅ : Set M))
    inferInstance

noncomputable def denseSet (u n t : M) : M :=
    {h ∈ (kpair.π₂ (kpair.π₂ u)) ^ (ω : M) ; InDenseSet h u n t}

noncomputable def truthSet (u t : M) : M := {h ∈ (kpair.π₂ (kpair.π₂ u)) ^ (ω : M)
    ; InTruthSet h u t}

lemma mem_denseSet_iff {u n t h : M} : h ∈ denseSet u n t ↔ InDenseSet h u n t := by
  rw [denseSet, mem_sep_iff]; exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

lemma mem_truthSet_iff {u t h : M} : h ∈ truthSet u t ↔ InTruthSet h u t := by
  rw [truthSet, mem_sep_iff]; exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

instance denseSet.kdefinable {K : Set M} : KFun₃ K (denseSet : M → M → M → M) := by
  have : KDef₄ K (fun a u n t : M => ∀ h, h ∈ a ↔ InDenseSet h u n t) := by kdefinability
  refine KDef.of_iff (Q := _) this fun v => ?_
  simp only [mem_ext_iff (x := v 0), mem_denseSet_iff]
  exact Iff.rfl

instance denseSet.definable : ℒₛₑₜ-function₃[M] denseSet := KDef.definable (K := (∅ : Set M))
    inferInstance

instance truthSet.kdefinable {K : Set M} : KFun₂ K (truthSet : M → M → M) := by
  have : KDef₃ K (fun a u t : M => ∀ h, h ∈ a ↔ InTruthSet h u t) := by kdefinability
  refine KDef.of_iff (Q := _) this fun v => ?_
  simp only [mem_ext_iff (x := v 0), mem_truthSet_iff]
  exact Iff.rfl

instance truthSet.definable : ℒₛₑₜ-function₂[M] truthSet := KDef.definable (K := (∅ : Set M))
    inferInstance

/-- Finite sequences of elements of a definably closed class belong to the class. -/
theorem IsDefClosed.finSeq_mem {K : Set M} (hK : IsDefClosed K)
    (hKd : ℒₛₑₜ-predicate (fun x => x ∈ K))
    {Y : M} (hY : ∀ y ∈ Y, y ∈ K) : ∀ s ∈ finSeq Y, s ∈ K := by
  have key : ∀ n ∈ (ω : M), ∀ s ∈ Y ^ n, s ∈ K := by
    apply naturalNumber_induction
    · clear * - hKd; definability
    · intro s hs
      have : s = ∅ := by
        ext z
        refine iff_of_false (fun hz => ?_) not_mem_empty
        obtain ⟨i, hi, -⟩ := mem_prod_iff.1 (subset_prod_of_mem_function hs z hz)
        exact not_mem_empty hi
      rw [this]; exact hK.empty_mem
    · intro n hn ih s hs
      have hsub : n ⊆ succ n := fun x hx => mem_succ_iff.2 (.inr hx)
      have h₁ := ih _ (restrict_mem_function' hs hsub)
      have h₂ := hY _ (value_mem hs (mem_succ_self n))
      rw [← append_eq hs]
      have : append (s ↾ n) (s ‘ n) = {⟨domain (s ↾ n), s ‘ n⟩ₖ} ∪ (s ↾ n) := by
        ext z; simp [append, mem_insert]
      rw [this]
      exact hK.union_mem (hK.singleton_mem (hK.kpair_mem (hK.domain_mem h₁) h₂)) h₁
  intro s hs
  obtain ⟨n, hn, hs⟩ := mem_finSeq_iff.1 hs
  exact key n hn s hs

lemma OD.finSeq_mem {p Y : M} (hY : ∀ y ∈ Y, y ∈ OD p) : ∀ s ∈ finSeq Y, s ∈ OD p :=
  (OD.isDefClosed p).finSeq_mem (by definability) hY

end ADPlus
