import ADPlus.ConeOrdinals
import ADPlus.DefinabilityCut

/-!
# The trace lemma

Let `(F_e)` be a degree system and `B` a set of reals. The **trace** of `B` at a real `x` is
`{e ∈ ω : F_e(x) ∈ B}`. If `B` is not definable from `q`, a real and ordinals, then on a cone of `x`
the trace of `B` at `x` is not definable from `⟨q, x⟩` and ordinals (`IsDegSys.trace_not_mem`). This
is Lemma `trace` of the manuscript.

*Proof.* Suppose the trace is definable for cofinally many `x`. By determinacy there are a real `t`
and, on a cone of `x`, an ordinal `ξ` such that for all `y` equivalent to `x` the trace of `B` at
`t * y` is the `ξ`-th member of `OD⟨q, t * y⟩`. Let `𝓑` be the set of all sets of Wadge rank at most
that of `B` with this property. Compare two members of `𝓑` by their least `ξ` on a cone. This is a
strict linear order. Since `𝓑` is an image of the reals, `DC_ℝ` shows that it is wellfounded. So `B`
is definable from `q`, `t` and ordinals. The proof in the manuscript uses the ordinal ultrapower by
the cone measure inside `L(D, ℝ)`; here only `AD` and `DC_ℝ` in `M` are used. -/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A set with a definable wellfounded strict linear order: all its elements are definable. -/
theorem IsDefClosed.subset_of_wf {K : Set M} (hK : IsDefClosed K) (ho : ∀ α, IsOrdinal α → α ∈ K)
    {X : M}
    (hX : X ∈ K) (R : M → M → Prop) (hR : KDef₂ K R)
        (hlin : ∀ a ∈ X, ∀ b ∈ X, a = b ∨ R a b ∨ R b a)
    (hwf : ∀ S : M, S ⊆ X → (∃ x, x ∈ S) → ∃ z ∈ S, ∀ y ∈ S, ¬ R y z) : ∀ b ∈ X, b ∈ K := by
  intro b hb
  obtain ⟨E, hEK, hE⟩ := hK.sep_mem (P := fun p => R (kpair.π₁ p) (kpair.π₂ p))
      (by clear * - hR; kdefinability)
    (hK.prod_mem hX hX)
  have hER : ∀ x ∈ X, ∀ y ∈ X, (⟨x, y⟩ₖ ∈ E ↔ R x y) := fun x hx y hy => by simp [hE, hx, hy]
  have hwf' : WellFoundedOn X E := fun S hS hne => by
    obtain ⟨z, hz, h⟩ := hwf S hS hne
    exact ⟨z, hz, fun y hy h' => h y hy ((hER y (hS y hy) z (hS z hz)).1 h')⟩
  obtain ⟨ρ, hρ⟩ := exists_rank hwf'
  have hρK : ρ ∈ K := hK.mem_of_unique (P := IsRankFunction X E)
      (by clear * - hX hEK; kdefinability) hρ
    fun ρ' h' => by
      have := hρ.1
      have := h'.1
      refine fun_ext_value h'.1 hρ.1 (h'.2.1.trans hρ.2.1.symm) fun a ha => ?_
      rw [h'.2.1] at ha
      exact h'.eq hwf' hρ (subset_refl _) (fun _ _ _ => Iff.rfl) a ha
  have hξ : ρ ‘ b ∈ K := ho _ (hρ.2.2 b hb).1
  refine hK.mem_of_unique (P := fun y => y ∈ X ∧ ρ ‘ y = ρ ‘ b) ?_ ⟨hb, rfl⟩ fun y ⟨hy, h'⟩ => ?_
  · have : KElem K (ρ ‘ b) := KElem.of_mem hξ
    clear hξ
    generalize ρ ‘ b = ξ at this ⊢
    clear * - hX hρK this; kdefinability
  · rcases hlin y hy b hb with h₁ | h₁ | h₁
    · exact h₁
    · have := hρ.lt hb hy ((hER _ hy _ hb).2 h₁)
      rw [h'] at this; exact absurd this (mem_irrefl _)
    · have := hρ.lt hy hb ((hER _ hb _ hy).2 h₁)
      rw [h'] at this; exact absurd this (mem_irrefl _)

/-- The trace of `B` at `x`: the set of all `e` with `F_e(x) ∈ B`. -/
noncomputable def trace (F B x : M) : M := {e ∈ (ω : M) ; rev F e x ∈ B}

lemma mem_trace_iff {F B x e : M} : e ∈ trace F B x ↔ e ∈ (ω : M) ∧ rev F e x ∈ B := by simp [trace]

instance trace.kdefinable {K : Set M} : KFun₃ K (trace : M → M → M → M) := by
  have : KDef₄ K (fun a F B x : M => ∀ e, e ∈ a ↔ e ∈ (ω : M) ∧ rev F e x ∈ B) := by kdefinability
  refine KDef.of_iff (Q := _) this fun v => ?_
  simp only [mem_ext_iff (x := v 0), mem_trace_iff]
  exact Iff.rfl

instance trace.definable : ℒₛₑₜ-function₃[M] trace := KDef.definable (K := (∅ : Set M))
    inferInstance

instance LII.kdefinable {K : Set M} : KFun₃ K (LII : M → M → M → M) := by
  have : KDef₄ K (fun a c s w : M => ∀ p, p ∈ a ↔ p ∈ (ω : M) ×ˢ (ω : M) ∧
      ∃ n, p = ⟨n, s ‘ (c ‘ (w ↾ (succ n)))⟩ₖ) := by kdefinability
  refine KDef.of_iff (Q := _) this fun v => ?_
  simp only [mem_ext_iff (x := v 0), LII, mem_sep_iff]
  exact Iff.rfl

/-- The trace of `B` at `t * y` is the `ξ`-th member of `OD⟨q, t * y⟩`, for all `y` equivalent to
`x`. -/
def TraceIdx (F c t q B x ξ : M) : Prop := IsOrdinal ξ ∧ ∀ y ∈ (ω : M) ^ (ω : M), RLe F x y →
    RLe F y x →
  trace F B (LII c t y) = enum ⟨q, LII c t y⟩ₖ ξ

/-- The least index of the trace. -/
def LeastIdx (F c t q B x ξ : M) : Prop := TraceIdx F c t q B x ξ ∧ ∀ η ∈ ξ,
    ¬ TraceIdx F c t q B x η

lemma TraceIdx.kdef {K : Set M} {F c t q : M} (hF : KElem K F) (hc : KElem K c) (ht : KElem K t)
    (hq : KElem K q) :
    KDef₃ K (TraceIdx F c t q) := by
  have h₁ : KFun₁ K (LII c t) := by kdefinability
  have h₂ : KFun₂ K (fun B y => trace F B (LII c t y)) := by kdefinability
  have h₃ : KFun₂ K (fun y ξ => enum ⟨q, LII c t y⟩ₖ ξ) := by kdefinability
  unfold TraceIdx
  generalize LII c t = T at h₁ h₂ h₃ ⊢
  kdefinability

lemma LeastIdx.kdef {K : Set M} {F c t q : M} (hF : KElem K F) (hc : KElem K c) (ht : KElem K t)
    (hq : KElem K q) :
    KDef₃ K (LeastIdx F c t q) := by
  have := TraceIdx.kdef hF hc ht hq
  unfold LeastIdx; kdefinability

lemma KDef.onCone {K : Set M} {F : M} {P : M → M → Prop} (hP : KDef₂ K P) (hF : KElem K F) :
    KDef₁ K (fun B => ∃ r ∈ (ω : M) ^ (ω : M), ∀ x ∈ (ω : M) ^ (ω : M), RLe F r x → P B x) := by
  kdefinability

lemma TraceIdx.hasIdx_kdef {K : Set M} {F c t q : M} (hF : KElem K F) (hc : KElem K c)
    (ht : KElem K t)
    (hq : KElem K q) : KDef₁ K (fun B => OnCone F fun x => ∃ ξ, TraceIdx F c t q B x ξ) := by
  have h₁ := TraceIdx.kdef hF hc ht hq
  have h₂ : KDef₂ K (fun B x => ∃ ξ, TraceIdx F c t q B x ξ) := by kdefinability
  unfold OnCone
  exact KDef.onCone h₂ hF

lemma powerReals_mem {K : Set M} (hK : IsDefClosed K) : ℘ ((ω : M) ^ (ω : M)) ∈ K :=
  hK.mem_of_unique (P := fun y => y = ℘ ((ω : M) ^ (ω : M))) (by kdefinability) rfl fun _ h => h

lemma traceIdx_definable (F c t q : M) : ℒₛₑₜ-relation₃ (TraceIdx F c t q) :=
  KDef.definable (K := (Set.univ : Set M))
    (TraceIdx.kdef (.of_mem trivial) (.of_mem trivial) (.of_mem trivial) (.of_mem trivial))

lemma leastIdx_definable (F c t q : M) : ℒₛₑₜ-relation₃ (LeastIdx F c t q) :=
  KDef.definable (K := (Set.univ : Set M))
    (LeastIdx.kdef (.of_mem trivial) (.of_mem trivial) (.of_mem trivial) (.of_mem trivial))

lemma LeastIdx.unique {F c t q B x ξ η : M} (h : LeastIdx F c t q B x ξ)
    (h' : LeastIdx F c t q B x η) : ξ = η := by
  have := h.1.1
  have := h'.1.1
  rcases IsOrdinal.mem_trichotomy (α := ξ) (β := η) with h₁ | h₁ | h₁
  · exact absurd h.1 (h'.2 _ h₁)
  · exact h₁
  · exact absurd h'.1 (h.2 _ h₁)

lemma TraceIdx.exists_least {F c t q B x ξ : M} (h : TraceIdx F c t q B x ξ) : ∃ η,
    LeastIdx F c t q B x η := by
  have := traceIdx_definable F c t q
  obtain ⟨η, ⟨-, h₁, h₂⟩, -⟩ := exists_least_ordinal (TraceIdx F c t q B x)
      (by clear * - this; definability) ⟨ξ, h.1, h⟩
  exact ⟨η, h₁, h₂⟩

/-- The least index for `B` is smaller than that for `B'` on a cone. -/
def IdxLT (F c t q B B' : M) : Prop := OnCone F fun x => ∃ ξ η, LeastIdx F c t q B x ξ ∧
    LeastIdx F c t q B' x η ∧ ξ ∈ η

lemma IdxLT.kdef {K : Set M} {F c t q : M} (hF : KElem K F) (hc : KElem K c) (ht : KElem K t)
    (hq : KElem K q) :
    KDef₂ K (IdxLT F c t q) := by
  have := LeastIdx.kdef hF hc ht hq
  unfold IdxLT OnCone; kdefinability

lemma IsWRk.eq (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) {ρ ρ' : M} (h : IsWRk ρ) (h' : IsWRk ρ')
    : ρ = ρ' :=
  fun_ext_value (IsFunction.of_mem h.mem_function) (IsFunction.of_mem h'.mem_function)
    ((domain_eq_of_mem_function h.mem_function).trans
      (domain_eq_of_mem_function h'.mem_function).symm) fun A hA => by
      rw [domain_eq_of_mem_function h.mem_function] at hA
      have hA := mem_power_iff.1 hA
      exact IsWadgeRank.unique hM hAD hDC (isReals_iff.2 rfl) (h.isWadgeRank hA) (h'.isWadgeRank hA)

lemma IsWRk.isRealImage_le (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) {ρ B X : M} (h : IsWRk ρ)
    (hB : B ⊆ (ω : M) ^ (ω : M)) (hX : ∀ A ∈ X, A ⊆ (ω : M) ^ (ω : M) ∧ ρ ‘ A ⊆ ρ ‘ B)
        : IsRealImage X := by
  have hd : ∀ C : M, ℒₛₑₜ-predicate (fun A : M => WLE A C) := fun C => by
    have : ℒₛₑₜ-relation[M] WLE := KDef.definable (K := (∅ : Set M)) inferInstance
    clear * - this; definability
  obtain ⟨X₁, h₁⟩ := separation_exists X (fun A => WLE A B) (hd _)
  obtain ⟨X₂, h₂⟩ := separation_exists X (fun A => WLE A (((ω : M) ^ (ω : M)) \ B)) (hd _)
  refine IsRealImage.mono ((isRealImage_wle B fun A hA => ((h₁ A).1 hA).2).union
    (isRealImage_wle _ fun A hA => ((h₂ A).1 hA).2)) fun A hA => ?_
  rcases h.wle_or' hM hAD hDC (hX A hA).1 hB (hX A hA).2 with h' | h'
  · exact mem_union_iff.2 (.inl ((h₁ A).2 ⟨hA, h'⟩))
  · exact mem_union_iff.2 (.inr ((h₂ A).2 ⟨hA, h'⟩))

namespace IsDegSys

variable {j c F t q : M} (h : IsDegSys j c F)

include h

lemma traceIdx_congr {B x y ξ : M} (hx : x ∈ (ω : M) ^ (ω : M)) (_hy : y ∈ (ω : M) ^ (ω : M))
    (hxy : RLe F x y)
    (hyx : RLe F y x) (h' : TraceIdx F c t q B x ξ) : TraceIdx F c t q B y ξ :=
  ⟨h'.1, fun z hz h₁ h₂ => h'.2 z hz (h.trans hz hxy h₁) (h.trans hx h₂ hyx)⟩

lemma leastIdx_congr {B x y ξ : M} (hx : x ∈ (ω : M) ^ (ω : M)) (hy : y ∈ (ω : M) ^ (ω : M))
    (hxy : RLe F x y)
    (hyx : RLe F y x) (h' : LeastIdx F c t q B x ξ) : LeastIdx F c t q B y ξ :=
  ⟨h.traceIdx_congr hx hy hxy hyx h'.1, fun η hη h₁ =>
      h'.2 η hη (h.traceIdx_congr hy hx hyx hxy h₁)⟩

/-- Two sets of reals whose traces agree at `t * x` for a cone of `x` are equal. -/
lemma eq_of_leastIdx (ht : ∀ u ∈ (ω : M) ^ (ω : M), ADPlus.LII c t u ∈ (ω : M) ^ (ω : M) ∧
    RLe F u (ADPlus.LII c t u))
    {B B' : M} (hB : B ⊆ (ω : M) ^ (ω : M)) (hB' : B' ⊆ (ω : M) ^ (ω : M))
    (h' : OnCone F fun x => ∃ ξ, LeastIdx F c t q B x ξ ∧ LeastIdx F c t q B' x ξ) : B = B' := by
  obtain ⟨r, hr, h'⟩ := h'
  have key : ∀ z ∈ (ω : M) ^ (ω : M), (z ∈ B ↔ z ∈ B') := fun z hz => by
    have hle := h.le_rpair hr hz
    have hx := rpair_mem h.coding hr hz
    obtain ⟨ξ, h₁, h₂⟩ := h' _ hx hle.1
    obtain ⟨e, he, hez⟩ := h.trans (ht _ hx).1 hle.2 (ht _ hx).2
    have : trace F B _ = trace F B' _ :=
      (h₁.1.2 _ hx (h.refl hx) (h.refl hx)).trans (h₂.1.2 _ hx (h.refl hx) (h.refl hx)).symm
    have := congrArg (e ∈ ·) this
    simpa [mem_trace_iff, he, hez] using this
  ext z
  exact ⟨fun hz => (key z (hB z hz)).1 hz, fun hz => (key z (hB' z hz)).2 hz⟩

lemma idxLT_linear (hM : M ⊨ ZF) (hAD : AD M)
    (ht : ∀ u ∈ (ω : M) ^ (ω : M), ADPlus.LII c t u ∈ (ω : M) ^ (ω : M) ∧
        RLe F u (ADPlus.LII c t u))
    {B B' : M} (hB : B ⊆ (ω : M) ^ (ω : M)) (hB' : B' ⊆ (ω : M) ^ (ω : M))
    (h₁ : OnCone F fun x => ∃ ξ, LeastIdx F c t q B x ξ)
        (h₂ : OnCone F fun x => ∃ ξ, LeastIdx F c t q B' x ξ) :
    B = B' ∨ IdxLT F c t q B B' ∨ IdxLT F c t q B' B := by
  have hd := leastIdx_definable F c t q
  rcases h.cone_or hM hAD (fun x => ∃ ξ η, LeastIdx F c t q B x ξ ∧ LeastIdx F c t q B' x η ∧ ξ ∈ η)
    (by clear * - hd; definability) (fun x hx y hy hxy hyx ⟨ξ, η, h₁, h₂, h₃⟩ =>
      ⟨ξ, η, h.leastIdx_congr hx hy hxy hyx h₁, h.leastIdx_congr hx hy hxy hyx h₂, h₃⟩) with h₃ | h₃
  · exact .inr (.inl h₃)
  rcases h.cone_or hM hAD (fun x => ∃ ξ η, LeastIdx F c t q B' x ξ ∧ LeastIdx F c t q B x η ∧ ξ ∈ η)
    (by clear * - hd; definability) (fun x hx y hy hxy hyx ⟨ξ, η, h₁, h₂, h₃⟩ =>
      ⟨ξ, η, h.leastIdx_congr hx hy hxy hyx h₁, h.leastIdx_congr hx hy hxy hyx h₂, h₃⟩) with h₄ | h₄
  · exact .inr (.inr h₄)
  · refine .inl (h.eq_of_leastIdx (q := q) ht hB hB'
      ((h.cone_and (h.cone_and h₁ h₂) (h.cone_and h₃ h₄)).mono fun x hx hh => ?_))
    obtain ⟨⟨⟨ξ, hξ⟩, η, hη⟩, h₅, h₆⟩ := hh
    have := hξ.1.1
    have := hη.1.1
    rcases IsOrdinal.mem_trichotomy (α := ξ) (β := η) with h' | rfl | h'
    · exact absurd ⟨ξ, η, hξ, hη, h'⟩ h₅
    · exact ⟨ξ, hξ, hη⟩
    · exact absurd ⟨η, ξ, hη, hξ, h'⟩ h₆

/-- The order is wellfounded on every image of the reals, by `DC_ℝ`. -/
lemma idxLT_wf (hDC : DCReal M) {X : M} (hX : IsRealImage X) (hne : ∃ x, x ∈ X) :
    ∃ z ∈ X, ∀ y ∈ X, ¬ IdxLT F c t q y z := by
  by_contra! hcon
  have hd := leastIdx_definable F c t q
  have hd' : ℒₛₑₜ-relation (IdxLT F c t q) := KDef.definable (K := (Set.univ : Set M))
    (IdxLT.kdef (.of_mem trivial) (.of_mem trivial) (.of_mem trivial) (.of_mem trivial))
  obtain ⟨E, hE⟩ := separation_exists (X ×ˢ X) (fun p => IdxLT F c t q (kpair.π₂ p) (kpair.π₁ p))
    (by clear * - hd'; definability)
  obtain ⟨f, hf, hfE⟩ := hDC.chain hX E hne fun x hx => by
    obtain ⟨y, hy, hyx⟩ := hcon x hx
    exact ⟨y, hy, (hE _).2 ⟨kpair_mem_iff.2 ⟨hx, hy⟩, by simpa using hyx⟩⟩
  have hlt : ∀ n ∈ (ω : M), IdxLT F c t q (f ‘ (succ n)) (f ‘ n) := fun n hn => by
    simpa using ((hE _).1 (hfE n hn)).2
  obtain ⟨r, hr, h'⟩ := h.cone_forall hDC (fun n x => ∃ ξ η, LeastIdx F c t q (f ‘ (succ n)) x ξ ∧
    LeastIdx F c t q (f ‘ n) x η ∧ ξ ∈ η) (by clear * - hd; definability) hlt
  have h' := h' r hr (h.refl hr)
  -- a least value of the index at `r`
  obtain ⟨ξ, ⟨-, ⟨n, hn, hξ⟩, hmin⟩, -⟩ := exists_least_ordinal
    (fun ξ => ∃ n ∈ (ω : M), LeastIdx F c t q (f ‘ n) r ξ) (by clear * - hd; definability) (by
      obtain ⟨ξ, η, -, hη, -⟩ := h' 0 zero_mem_ω
      exact ⟨η, hη.1.1, 0, zero_mem_ω, hη⟩)
  obtain ⟨ξ', η, h₁, h₂, h₃⟩ := h' n hn
  rw [h₂.unique hξ] at h₃
  exact hmin _ h₃ ⟨_, ω_succ_closed hn, h₁⟩

/-- **Uniformly definable traces.** If on a cone of `x` the trace of `B` at `t * y` is the `ξ(x)`-th
member of `OD⟨q, t * y⟩` for all `y` equivalent to `x`, then `B` is definable from `q`, `t` and
ordinals. -/
theorem mem_OD_of_traceIdx (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) (hF : F ∈ OD q)
    (hc : c ∈ OD q)
    (ht : ∀ u ∈ (ω : M) ^ (ω : M), ADPlus.LII c t u ∈ (ω : M) ^ (ω : M) ∧
        RLe F u (ADPlus.LII c t u))
    {B : M} (hB : B ⊆ (ω : M) ^ (ω : M)) (h' : OnCone F fun x => ∃ ξ, TraceIdx F c t q B x ξ)
        : B ∈ OD ⟨q, t⟩ₖ := by
  have hK := OD.isDefClosed (⟨q, t⟩ₖ : M)
  have hqt := of_kpair_OD (self_mem_OD (⟨q, t⟩ₖ : M))
  have hF := OD.subset_of_mem hqt.1 hF
  have hc := OD.subset_of_mem hqt.1 hc
  have ho : ∀ α : M, IsOrdinal α → α ∈ OD (⟨q, t⟩ₖ : M) := fun α hα => ordinal_mem_OD _ hα
  obtain ⟨ρ, hρ⟩ := hAD.exists_isWRk hM hDC
  have hρK : ρ ∈ OD (⟨q, t⟩ₖ : M) := hK.mem_of_unique (P := IsWRk) inferInstance hρ fun ρ' h' =>
    h'.eq hM hAD hDC hρ
  obtain ⟨X, hXK, hX⟩ := hK.sep_mem (A := ℘ ((ω : M) ^ (ω : M))) (P := fun B' => ρ ‘ B' ⊆ ρ ‘ B ∧
    OnCone F fun x => ∃ ξ, TraceIdx F c t q B' x ξ) (by
      have hβ : KElem (OD (⟨q, t⟩ₖ : M)) (ρ ‘ B) := .of_mem (ho _ (hρ.isOrdinal hB))
      have h₁ := TraceIdx.hasIdx_kdef (.of_mem hF) (.of_mem hc) (.of_mem hqt.2) (.of_mem hqt.1)
      have h₂ : KElem (OD (⟨q, t⟩ₖ : M)) ρ := .of_mem hρK
      generalize ρ ‘ B = β at hβ ⊢
      clear * - hβ h₁ h₂
      exact KDef.and (by kdefinability) h₁)
    (powerReals_mem hK)
  have hsub : ∀ B' ∈ X, B' ⊆ (ω : M) ^ (ω : M) := fun B' hB' => mem_power_iff.1 ((hX B').1 hB').1
  have hle : ∀ B' ∈ X, OnCone F fun x => ∃ ξ, LeastIdx F c t q B' x ξ := fun B' hB' =>
    ((hX B').1 hB').2.2.mono fun x _ ⟨ξ, hξ⟩ => hξ.exists_least
  have hXim : IsRealImage X := hρ.isRealImage_le hM hAD hDC hB fun A hA =>
      ⟨hsub A hA, ((hX A).1 hA).2.1⟩
  exact hK.subset_of_wf ho hXK (IdxLT F c t q)
    (IdxLT.kdef (.of_mem hF) (.of_mem hc) (.of_mem hqt.2) (.of_mem hqt.1))
    (fun a ha b hb => h.idxLT_linear hM hAD ht (hsub a ha) (hsub b hb) (hle a ha) (hle b hb))
    (fun S hS hne => h.idxLT_wf hDC (hXim.mono hS) hne) B
    ((hX B).2 ⟨mem_power_iff.2 hB, subset_refl _, h'⟩)

/-- **The trace lemma.** If `B` is not definable from `q`, a real and ordinals, then on a cone of
`x` the trace of `B` at `x` is not definable from `⟨q, x⟩` and ordinals. -/
theorem trace_not_mem (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) (hF : F ∈ OD q) (hc : c ∈ OD q)
    {B : M}
    (hB : B ⊆ (ω : M) ^ (ω : M)) (hBq : B ∉ RealOD q) : OnCone F fun x =>
        trace F B x ∉ OD ⟨q, x⟩ₖ := by
  rw [← not_cofinal_iff (P := fun x => trace F B x ∈ OD ⟨q, x⟩ₖ)]
  intro hcof
  -- `Q x ξ`: `ξ` is an index of the trace at some real equivalent to `x`
  let Q : M → M → Prop := fun x ξ => IsOrdinal ξ ∧ ∃ y ∈ (ω : M) ^ (ω : M), RLe F x y ∧ RLe F y x ∧
    trace F B y = enum ⟨q, y⟩ₖ ξ
  let L : M → M → Prop := fun x ξ => Q x ξ ∧ ∀ η ∈ ξ, ¬ Q x η
  have hQd : ℒₛₑₜ-relation Q := by clear * -; definability
  have hLd : ℒₛₑₜ-relation L := by clear * - hQd; definability
  have hLu : ∀ x ξ η, L x ξ → L x η → ξ = η := fun x ξ η h₁ h₂ => by
    have := h₁.1.1
    have := h₂.1.1
    rcases IsOrdinal.mem_trichotomy (α := ξ) (β := η) with h' | h' | h'
    · exact absurd h₁.1 (h₂.2 _ h')
    · exact h'
    · exact absurd h₂.1 (h₁.2 _ h')
  have hQc : ∀ x ∈ (ω : M) ^ (ω : M), ∀ y ∈ (ω : M) ^ (ω : M), RLe F x y → RLe F y x → ∀ ξ, Q x ξ →
      Q y ξ :=
    fun x hx y hy hxy hyx ξ ⟨ho, z, hz, h₁, h₂, h₃⟩ =>
        ⟨ho, z, hz, h.trans hz hyx h₁, h.trans hy h₂ hxy, h₃⟩
  have hLc : ∀ x ∈ (ω : M) ^ (ω : M), ∀ y ∈ (ω : M) ^ (ω : M), RLe F x y → RLe F y x → ∀ ξ, L x ξ →
      L y ξ :=
    fun x hx y hy hxy hyx ξ ⟨h₁, h₂⟩ => ⟨hQc x hx y hy hxy hyx ξ h₁, fun η hη h' =>
      h₂ η hη (hQc y hy x hx hyx hxy η h')⟩
  obtain ⟨t, htr, ht⟩ := h.exists_pointed hM hAD (fun x => ∃ ξ, L x ξ ∧
      trace F B x = enum ⟨q, x⟩ₖ ξ) (by
      clear * - hLd; definability) (by
    intro s hs
    obtain ⟨x, hx, hsx, hxt⟩ := hcof s hs
    obtain ⟨ξ, hξ, hxt⟩ := hxt
    obtain ⟨η, ⟨-, h₁, h₂⟩, -⟩ := exists_least_ordinal (Q x) (by clear * - hQd; definability)
      ⟨ξ, hξ, hξ, x, hx, h.refl hx, h.refl hx, hxt⟩
    obtain ⟨hη, y, hy, hxy, hyx, h₃⟩ := h₁
    exact ⟨y, hy, h.trans hy hsx hxy, η, hLc x hx y hy hxy hyx η ⟨⟨hη, y, hy, hxy, hyx, h₃⟩, h₂⟩,
        h₃⟩)
  refine hBq ⟨t, htr, h.mem_OD_of_traceIdx hM hAD hDC hF hc (fun u hu =>
      ⟨(ht u hu).1, (ht u hu).2.2⟩) hB
    ⟨t, htr, fun x hx htx => ?_⟩⟩
  obtain ⟨hx', ⟨ξ, hξ, -⟩, hxx'⟩ := ht x hx
  refine ⟨ξ, hξ.1.1, fun y hy hxy hyx => ?_⟩
  obtain ⟨hy', ⟨η, hη, h₁⟩, hyy'⟩ := ht y hy
  have e₁ := h.LII_equiv hx htx
  have e₂ := h.LII_equiv hy (h.trans hy htx hxy)
  rw [h₁, hLu _ _ _ (hLc _ hx' _ hy' (h.trans hy' (h.trans hy e₁ hxy) hyy')
    (h.trans hx' (h.trans hx e₂ hyx) hxx') _ hξ) hη]

end IsDegSys

end ADPlus
