import ADPlus.CutClass

/-!
# The definability cut

Let `K` be a cut class, for example the class of all sets definable from ordinals, reals and a fixed
set `A`, and suppose that not every set of reals belongs to `K`. Under `AD + DC_ℝ` there is an
ordinal `λ` such that the sets of reals in `K` are exactly those of Wadge rank less than `λ`
(`IsCutClass.exists_cut`). Moreover

* no element of `K` maps the reals onto `λ`, while every `α < λ` is the image of the reals under an
  element of `K` (`IsCut.lt_of_surj`, `IsCut.exists_surj`);
* `λ` is an uncountable limit ordinal and a cardinal (`IsCut.isInfCard`).

This is the manuscript's Lemma `cut`. The manuscript uses a theorem of Kechris, Solovay and Steel
for the equality of `λ` with the supremum of the lengths of prewellorderings in `K`. For classes
given by definability the equality has a direct proof, by the construction of `ADPlus.JumpSequence`.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {K : Set M}

/-- `π` maps `X` onto `α`. -/
def Onto (π X α : M) : Prop := π ∈ α ^ X ∧ ∀ β ∈ α, ∃ x ∈ X, π ‘ x = β

instance : KDef₃ K (Onto : M → M → M → Prop) := by unfold Onto; kdefinability

/-- `lam` is the least Wadge rank of a set of reals outside `K`: the sets of reals in `K` are those
of smaller rank, and `lam` is the rank of some set. -/
structure IsCut (K : Set M) (ρ lam : M) : Prop where
  rk : IsWRk ρ
  ord : IsOrdinal lam
  mem_iff : ∀ B ⊆ (ω : M) ^ (ω : M), (B ∈ K ↔ ρ ‘ B ∈ lam)
  attained : ∃ B ⊆ (ω : M) ^ (ω : M), ρ ‘ B = lam

/-- A function on `X` with values in `Y` belongs to `Y ^ X`. -/
lemma mem_function_of_values {f X Y : M} (hf : IsFunction f) (hd : domain f = X)
    (h : ∀ x ∈ X, f ‘ x ∈ Y) : f ∈ Y ^ X := by
  have hf' : f ∈ range f ^ X := hd ▸ hf.mem_function
  refine mem_function.intro (fun p hp => ?_) fun x hx =>
    ⟨_, kpair_value_mem hf' hx, fun y hy => (value_eq hf' hy).symm⟩
  obtain ⟨x, hx, y, -, rfl⟩ := mem_prod_iff.1 (subset_prod_of_mem_function hf' p hp)
  exact kpair_mem_iff.2 ⟨hx, value_eq hf' hp ▸ h x hx⟩

/-- The preimages of `B` under coded continuous functions belong to `K` if `B` does. -/
lemma IsCutClass.wle_mem (hK : IsCutClass K) {A B : M} (h : WLE A B) (hB : B ∈ K) : A ∈ K := by
  obtain ⟨e, heK, he⟩ := hK.enum
  obtain ⟨r, hr, rfl⟩ := h.exists_cpre he
  have := hK.real r hr
  exact hK.mem_of_elem (by kdefinability)

lemma IsCutClass.compl_mem (hK : IsCutClass K) {A : M} (hA : A ∈ K) :
    ((ω : M) ^ (ω : M)) \ A ∈ K := hK.mem_of_elem (by kdefinability)

/-- **The cut exists.** -/
theorem IsCutClass.exists_cut (hK : IsCutClass K) (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M)
    (hne : ∃ B ⊆ (ω : M) ^ (ω : M), B ∉ K) : ∃ ρ lam : M, IsCut K ρ lam := by
  obtain ⟨ρ, hρ⟩ := hAD.exists_isWRk hM hDC
  obtain ⟨B, hB, hBK⟩ := hne
  have hKd := hK.definable
  obtain ⟨lam, ⟨hlam, ⟨B₀, hB₀, hB₀K, rfl⟩, hmin⟩, -⟩ := exists_least_ordinal
    (fun α => ∃ B ⊆ (ω : M) ^ (ω : M), B ∉ K ∧ ρ ‘ B = α) (by clear * - hKd; definability)
    ⟨_, hρ.isOrdinal hB, B, hB, hBK, rfl⟩
  refine ⟨ρ, _, hρ, hlam, fun C hC => ⟨fun hCK => ?_, fun h => ?_⟩, B₀, hB₀, rfl⟩
  · by_contra hcon
    have hle : ρ ‘ B₀ ⊆ ρ ‘ C := by
      have := hρ.isOrdinal hC
      rcases IsOrdinal.mem_trichotomy (α := ρ ‘ B₀) (β := ρ ‘ C) with h | h | h
      · exact this.transitive _ h
      · exact h ▸ subset_refl _
      · exact absurd h hcon
    rcases hρ.wle_or hM hAD hDC hB₀ hC hle with h | h
    · exact hB₀K (hK.wle_mem h hCK)
    · exact hB₀K (sdiff_sdiff_reals hB₀ ▸ hK.compl_mem (hK.wle_mem h hCK))
  · by_contra hcon
    exact hmin _ h ⟨C, hC, hcon, rfl⟩

namespace IsCut

variable {ρ lam : M} (h : IsCut K ρ lam) (hK : IsCutClass K) (hM : M ⊨ ZF) (hAD : AD M)
  (hDC : DCReal M)

include h hK

include hM hAD in
/-- **An ordinal that is an image of the reals under an element of `K` is less than `lam`.** -/
theorem lt_of_surj {π α : M} (hα : IsOrdinal α) (hπK : π ∈ K)
    (hπ : ∀ β ∈ α, ∃ x ∈ (ω : M) ^ (ω : M), π ‘ x = β) : α ∈ lam := by
  obtain ⟨j, hjK, hj⟩ := hK.coding
  obtain ⟨e, heK, he⟩ := hK.enum
  have hα' : IsOrdinal (succ α) := hα.succ
  obtain ⟨f, hf⟩ := exists_isJumpSeq j e π hα'
  have hαK := hK.ord _ hα'
  have hfK : f ∈ K := by
    refine hK.closed.mem_of_unique (P := IsJumpSeq j e π (succ α)) ?_ hf fun g hg =>
        hg.unique hα' hf
    unfold IsJumpSeq IsRec
    kdefinability
  -- the rank of `f(ξ)` is at least `ξ`
  have hr : ∀ ξ ∈ succ α, ξ ⊆ ρ ‘ (f ‘ ξ) := by
    obtain ⟨S, hS⟩ := separation_exists (succ α) (fun ξ => ¬ ξ ⊆ ρ ‘ (f ‘ ξ))
      (by clear * -; definability)
    by_contra! hcon
    obtain ⟨ξ, hξ, hξ'⟩ := hcon
    obtain ⟨z, hz, hmin⟩ := exists_least_value (S := S) (fun x => x) (by definability)
      (fun x hx => IsOrdinal.of_mem ((hS x).1 hx).1) ⟨ξ, (hS ξ).2 ⟨hξ, hξ'⟩⟩
    obtain ⟨hzα, hz⟩ := (hS z).1 hz
    refine hz fun η hη => ?_
    have hηα := hα'.transitive _ hzα _ hη
    have hηle : η ⊆ ρ ‘ (f ‘ η) := by
      by_contra hcon; exact hmin η ((hS η).2 ⟨hηα, hcon⟩) hη
    have hlt := h.rk.lt (hf.subset hηα) (hf.subset hzα) (hf.wlt hM hAD hj he hα' hzα hη
      (hπ η (by
        rcases mem_succ_iff.1 hzα with rfl | hz'
        · exact hη
        · exact hα.transitive _ hz' _ hη)))
    have ho := h.rk.isOrdinal (hf.subset hzα)
    have ho' := h.rk.isOrdinal (hf.subset hηα)
    have : IsOrdinal η := .of_mem hηα
    rcases IsOrdinal.subset_iff.1 hηle with h' | h'
    · exact h' ▸ hlt
    · exact ho.transitive _ hlt _ h'
  have hsα := mem_succ_self α
  have hfα : f ‘ α ∈ K := hK.mem_of_elem (by have := hK.ord _ hα; kdefinability)
  have hlt := (h.mem_iff _ (hf.subset hsα)).1 hfα
  have := h.ord
  have := IsOrdinal.of_mem hlt
  rcases IsOrdinal.subset_iff.1 (hr α hsα) with h' | h'
  · exact h' ▸ hlt
  · exact h.ord.transitive _ hlt _ h'

include hM hAD hDC in
/-- **Every ordinal up to a given `β < lam` is an image of the reals under an element of `K`.** -/
theorem exists_surj_succ {β : M} (hβ : β ∈ lam) :
    ∃ π ∈ K, Onto π ((ω : M) ^ (ω : M)) (succ β) := by
  classical
  obtain ⟨e, heK, he⟩ := hK.enum
  obtain ⟨B₀, hB₀, rfl⟩ := h.attained
  obtain ⟨C, hC, rfl⟩ := h.rk.exists_eq hM hAD hDC hB₀ hβ
  have hCK := (h.mem_iff C hC).2 hβ
  have hρK : ρ ∈ K := hK.closed.mem_of_unique (P := IsWRk) inferInstance h.rk fun ρ' h' =>
    fun_ext_value (IsFunction.of_mem h'.mem_function) (IsFunction.of_mem h.rk.mem_function)
      ((domain_eq_of_mem_function h'.mem_function).trans
        (domain_eq_of_mem_function h.rk.mem_function).symm) fun A hA => by
      rw [domain_eq_of_mem_function h'.mem_function] at hA
      have hA := mem_power_iff.1 hA
      exact IsWadgeRank.unique hM hAD hDC (isReals_iff.2 rfl) (h'.isWadgeRank hA)
          (h.rk.isWadgeRank hA)
  have ho := h.rk.isOrdinal hC
  have h0 : (0 : M) ∈ succ (ρ ‘ C) := by
    have : IsOrdinal (succ (ρ ‘ C)) := ho.succ
    exact IsOrdinal.empty_mem_iff_nonempty.2 ⟨_, mem_succ_self _⟩
  let F : M → M := fun x => if ρ ‘ (cpre e x C) ∈ succ (ρ ‘ C) then ρ ‘ (cpre e x C) else 0
  have hFd : KFun₁ K F := by
    have : KDef₂ K fun y x : M => (ρ ‘ (cpre e x C) ∈ succ (ρ ‘ C) ∧ y = ρ ‘ (cpre e x C)) ∨
        (ρ ‘ (cpre e x C) ∉ succ (ρ ‘ C) ∧ y = 0) := by
      refine .or (.and ?_ ?_) (.and ?_ ?_) <;> kdefinability
    refine this.of_iff fun v => ?_
    simp only [F, eq_ite_iff]
    exact Iff.rfl
  obtain ⟨π, hπK, hπf, hπd, hv⟩ := hK.exists_graph hK.reals_mem F hFd
  refine ⟨π, hπK, mem_function_of_values hπf hπd fun x hx => ?_, fun ξ hξ => ?_⟩
  · rw [hv x hx]; simp only [F]; split_ifs with h; exacts [h, h0]
  · -- `ξ` is the rank of some `D`, and `D` or its complement is reducible to `C`
    obtain ⟨D, hD, rfl⟩ : ∃ D ⊆ (ω : M) ^ (ω : M), ρ ‘ D = ξ := by
      rcases mem_succ_iff.1 hξ with rfl | hξ
      · exact ⟨C, hC, rfl⟩
      · exact h.rk.exists_eq hM hAD hDC hC hξ
    have hle : ρ ‘ D ⊆ ρ ‘ C := by
      rcases mem_succ_iff.1 hξ with h' | h'
      · exact h' ▸ subset_refl _
      · exact ho.transitive _ h'
    obtain ⟨D', hD', hD'C⟩ : ∃ D', ρ ‘ D' = ρ ‘ D ∧ WLE D' C := by
      rcases h.rk.wle_or hM hAD hDC hD hC hle with h' | h'
      · exact ⟨D, rfl, h'⟩
      · exact ⟨_, h.rk.compl hM hAD hDC hD, h'⟩
    obtain ⟨r, hr, rfl⟩ := hD'C.exists_cpre he
    refine ⟨r, hr, ?_⟩
    rw [hv r hr]
    simp only [F, hD', hξ, ite_true]

end IsCut

end ADPlus
