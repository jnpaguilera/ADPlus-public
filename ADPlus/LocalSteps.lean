import ADPlus.LocalSets

/-!
# One step of the local construction

The situation (`IsLocal`): `X` is a set of reals in `OD p`, `Y` the set of nonempty members of
`IB p X`, which is a countable alphabet, and `f` chooses decision codes for the set `A`. Conditions
are triples `(s, t, k)` with `Valid Y s t k`; they stand for the set `cond s t k`.

Let `x ∈ cond s t k`. The condition can be extended, keeping `x` in the set, so that
* the value of the generic sequence at the digit `n` is decided (`digit_step`);
* the second sequence is forced into the `n`-th dense set (`dense_step`). This is the only place
  where the closure of `IB p X` under unions of families in `OD p` is used.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The standing assumptions of the local step. -/
structure IsLocal (p X A j c f Y : M) : Prop where
  hX : X ∈ OD p
  hXR : X ⊆ (ω : M) ^ (ω : M)
  coding : IsCoding j
  seq : c ∈ (ω : M) ^ finSeq (ω : M)
  inj : ∀ s ∈ finSeq (ω : M), ∀ t ∈ finSeq (ω : M), c ‘ s = c ‘ t → s = t
  code : ∀ w ∈ (ω : M) ^ (ω : M), DecisionCode j c A w (f ‘ w)
  hY : ∀ C, C ∈ Y ↔ C ∈ IB p X ∧ C ≠ ∅
  alpha : IsAlphabet Y
  param : (⟨⟨j, c⟩ₖ, ⟨f, Y⟩ₖ⟩ₖ : M) ∈ OD p

lemma ne_empty_iff {C : M} : C ≠ ∅ ↔ ∃ x, x ∈ C := by
  constructor
  · intro h; by_contra! hcon; exact h (by ext x; exact iff_of_false (hcon x) not_mem_empty)
  · rintro ⟨x, hx⟩ rfl; exact not_mem_empty hx

/-- An extension of a finite sequence of sets does not change the conditions. -/
lemma Valid.extend {Y s s' t k : M} (h : Valid Y s t k) (hs' : s' ∈ finSeq Y) (hs : s ⊆ s') :
    Valid Y s' t k ∧ cond s' t k = cond s t k := by
  refine ⟨⟨hs', h.2.1, h.2.2.1, fun i hi => domain_mono hs _ (h.2.2.2 i hi)⟩, ?_⟩
  exact (h.cond_ext (IsFunction.of_mem (fs_dom hs').2) hs h.finInf (IsFunction.of_mem h.2.2.1)
      (subset_refl _) k (by simp)).1

/-- Every nonempty set `B ⊆ cond s t k` in the alphabet is the set of an extension. -/
lemma Valid.exists_shrink {Y s t k B : M} (h : Valid Y s t k) (hB : B ∈ Y) (hsub : B ⊆ cond s t k) :
    ∃ s' ∈ finSeq Y, ∃ t', s ⊆ s' ∧ t ⊆ t' ∧ Valid Y s' t' (succ k) ∧ cond s' t' (succ k) = B := by
  obtain ⟨hs', hd⟩ := append_fs h.1 hB
  obtain ⟨h₁, h₂⟩ := h.extend hs' (append_sub s B)
  have hB' : (ADPlus.append s B) ‘ (domain s) = B := append_value (fs_dom h.1).2 hB
  obtain ⟨h₃, h₄⟩ := h₁.append (i := domain s) (by rw [hd]; simp) (by rw [hB', h₂]; exact hsub)
  exact ⟨_, hs', _, append_sub s B, append_sub t _, h₃, h₄.trans hB'⟩

/-- Extensions `s₂ ⊇ s` and `t₂ ⊇ t` can be completed to a condition, which is below the given one.
-/
lemma Valid.exists_long {Y s t k s₂ t₂ : M} (hY : ∃ y, y ∈ Y) (h : Valid Y s t k)
    (hs₂ : s₂ ∈ finSeq Y) (hss : s ⊆ s₂)
    (ht₂ : t₂ ∈ finSeq (ω : M)) (htt : t ⊆ t₂) : ∃ s₃ ∈ finSeq Y, s₂ ⊆ s₃ ∧ ∃ k₂, Valid Y s₃ t₂ k₂ ∧
      cond s₃ t₂ k₂ ⊆ cond s t k := by
  obtain ⟨hd, ht⟩ := fs_dom ht₂
  have hsub : succ k ⊆ domain t₂ := by
    have := domain_mono htt
    rwa [domain_eq_of_mem_function h.2.2.1] at this
  obtain ⟨k₂, hk₂, he⟩ : ∃ k₂ ∈ (ω : M), domain t₂ = succ k₂ := by
    rcases zero_or_succ _ hd with h0 | ⟨k₂, hk₂, he⟩
    · exact absurd (h0 ▸ hsub k (by simp)) not_mem_empty
    · exact ⟨k₂, hk₂, he⟩
  rw [he] at ht hsub
  obtain ⟨m, hm, hmb⟩ := exists_range_bound (ω_succ_closed hk₂) t₂ ht
  obtain ⟨s₃, hs₃, hss₃, hms⟩ := ADPlus.exists_long hY hs₂ hm
  have hv : Valid Y s₃ t₂ k₂ := ⟨hs₃, hk₂, ht, fun i hi => hms _ (hmb i hi)⟩
  refine ⟨s₃, hs₃, hss₃, k₂, hv, ?_⟩
  have h₁ := cond_anti (s := s₃) hv.finInf k₂ hk₂ k (hsub k (by simp))
  rwa [(h.cond_ext (IsFunction.of_mem (fs_dom hs₃).2) (subset_trans hss hss₃)
      hv.finInf (IsFunction.of_mem ht) htt k
    (by simp)).1] at h₁

namespace IsLocal

variable {p X A j c f Y : M} (h : IsLocal p X A j c f Y)

include h

lemma cond_mem_IB {s t k : M} (hv : Valid Y s t k) : cond s t k ∈ IB p X :=
    ((h.hY _).1 hv.cond_mem).1

/-- **Deciding a digit.** -/
theorem digit_step {s t k x n : M} (hv : Valid Y s t k) (hx : x ∈ cond s t k) (hn : n ∈ (ω : M)) :
    ∃ s' ∈ finSeq Y, ∃ t', s ⊆ s' ∧ t ⊆ t' ∧ Valid Y s' t' (succ k) ∧ x ∈ cond s' t' (succ k) ∧
      cond s' t' (succ k) ⊆ basicSet X n (x ‘ n) := by
  have hxX := IB.sub (h.cond_mem_IB hv) x hx
  have hB := IB.inter h.hX (h.cond_mem_IB hv) (IB.basic h.hX hn (value_mem (h.hXR x hxX) hn))
  have hxB : x ∈ cond s t k ∩ basicSet X n (x ‘ n) :=
      mem_inter_iff.2 ⟨hx, mem_basicSet_iff.2 ⟨hxX, rfl⟩⟩
  obtain ⟨s', hs', t', hss, htt, hv', hc⟩ := hv.exists_shrink ((h.hY _).2 ⟨hB,
      ne_empty_iff.2 ⟨x, hxB⟩⟩)
    fun y hy => (mem_inter_iff.1 hy).1
  exact ⟨s', hs', t', hss, htt, hv', hc ▸ hxB, hc ▸ fun y hy => (mem_inter_iff.1 hy).2⟩

/-- The family of all conditions below `(s, t)` that force the second sequence into the `n`-th dense
set. -/
lemma exists_family {s t n : M} (hs : s ∈ finSeq Y) (ht : t ∈ finSeq (ω : M)) (hn : n ∈ (ω : M)) :
    ∃ E ∈ OD p, ∀ C, C ∈ E ↔ C ∈ ℘ X ∧ ∃ s' ∈ finSeq Y, ∃ t' ∈ finSeq (ω : M), ∃ k',
        Valid Y s' t' k' ∧ s ⊆ s' ∧ t ⊆ t' ∧
      ComOn Y s' (denseSet ⟨⟨j, c⟩ₖ, ⟨f, Y⟩ₖ⟩ₖ n t') ∧ C = cond s' t' k' := by
  have hK := OD.isDefClosed p
  have hYp : Y ∈ OD p := (of_kpair_OD (of_kpair_OD h.param).2).2
  have h₁ : KElem (OD p) (⟨⟨j, c⟩ₖ, ⟨f, Y⟩ₖ⟩ₖ : M) := .of_mem h.param
  have h₂ : KElem (OD p) Y := .of_mem hYp
  have h₃ : KElem (OD p) s := .of_mem (OD.finSeq_mem (fun C hC => IB.mem_OD ((h.hY C).1 hC).1) s hs)
  have h₄ : KElem (OD p) t := .of_mem (OD.finSeq_mem (fun i hi =>
      ordinal_mem_OD _ (IsOrdinal.nat hi)) t ht)
  have h₅ : KElem (OD p) n := .of_mem (ordinal_mem_OD _ (IsOrdinal.nat hn))
  have hPX : ℘ X ∈ OD p := by
    have := hK.fun_mem (f := fun v : Fin 1 → M => ℘ (v 0)) (by kdefinability) (v := ![X])
        (by simpa using h.hX)
    simpa using this
  refine hK.sep_mem ?_ hPX
  generalize (⟨⟨j, c⟩ₖ, ⟨f, Y⟩ₖ⟩ₖ : M) = u at h₁ ⊢
  clear * - h₁ h₂ h₃ h₄ h₅
  kdefinability

/-- Every sequence of sets has dense sets, so some of them is met by one finite sequence for
comeagerly many extensions. -/
lemma exists_dense_member (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) {s t n : M}
    (hs : s ∈ finSeq Y)
    (ht : t ∈ finSeq (ω : M)) (hn : n ∈ (ω : M)) : ∃ s' ∈ finSeq Y, s ⊆ s' ∧ ∃ t' ∈ finSeq (ω : M),
        t ⊆ t' ∧
      ComOn Y s' (denseSet ⟨⟨j, c⟩ₖ, ⟨f, Y⟩ₖ⟩ₖ n t') := by
  obtain ⟨Z, hZ⟩ := separation_exists ((ω : M) ×ˢ (Y ^ (ω : M))) (fun z => ∃ t' ∈ finSeq (ω : M),
    c ‘ t' = kpair.π₁ z ∧ t ⊆ t' ∧ InDenseSet (kpair.π₂ z) ⟨⟨j, c⟩ₖ, ⟨f, Y⟩ₖ⟩ₖ n t')
        (by clear * -; definability)
  have hZ' : ∀ m h, ⟨m, h⟩ₖ ∈ Z ↔ (m ∈ (ω : M) ∧ h ∈ Y ^ (ω : M)) ∧ ∃ t' ∈ finSeq (ω : M),
      c ‘ t' = m ∧ t ⊆ t' ∧ InDenseSet h ⟨⟨j, c⟩ₖ, ⟨f, Y⟩ₖ⟩ₖ n t' := fun m h => by
    rw [hZ]; simp only [kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  have hBd : ℒₛₑₜ-function₁ (fun m : M => {h ∈ Y ^ (ω : M) ; ⟨m, h⟩ₖ ∈ Z}) := by
    have : ℒₛₑₜ-relation (fun y m : M => ∀ h, h ∈ y ↔ h ∈ Y ^ (ω : M) ∧ ⟨m, h⟩ₖ ∈ Z) :=
        by clear * -; definability
    exact this.of_iff fun v => by rw [mem_ext_iff]; simp only [mem_sep_iff]; exact Iff.rfl
  obtain ⟨m, hm, s', hs', hss, hcom⟩ := hAD.exists_comOn hM hDC h.alpha _ hBd hs fun g hg _ => by
    obtain ⟨-, hd, -⟩ := h.code _ (codeReal_spec (h := g) h.coding).1
    obtain ⟨d, hd, htd, hdD⟩ := hd n hn t ht
    exact ⟨c ‘ d, value_mem h.seq hd, mem_sep_iff.2 ⟨hg,
        (hZ' _ _).2 ⟨⟨value_mem h.seq hd, hg⟩, d, hd, rfl, htd,
      by simpa using hg, by simpa [chosen] using hdD⟩⟩⟩
  obtain ⟨g, hg, -, -⟩ := hcom.nonempty h.alpha hs'
  obtain ⟨-, t', ht', hct, htt, -⟩ := (hZ' _ _).1 (mem_sep_iff.1 hg).2
  refine ⟨s', hs', hss, t', ht', htt, hcom.mono_right fun g' hg' _ => ?_⟩
  obtain ⟨-, t'', ht'', hct', -, h'⟩ := (hZ' _ _).1 (mem_sep_iff.1 hg').2
  obtain rfl := h.inj _ ht'' _ ht' (hct'.trans hct.symm)
  exact mem_denseSet_iff.2 h'

/-- **Entering a dense set.** -/
theorem dense_step (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) {s t k x n : M} (hv : Valid Y s t k)
    (hx : x ∈ cond s t k) (hn : n ∈ (ω : M)) : ∃ s' ∈ finSeq Y, ∃ t' ∈ finSeq (ω : M), ∃ k',
        s ⊆ s' ∧ t ⊆ t' ∧
      Valid Y s' t' k' ∧ x ∈ cond s' t' k' ∧ ComOn Y s' (denseSet ⟨⟨j, c⟩ₖ, ⟨f, Y⟩ₖ⟩ₖ n t') := by
  have htf : t ∈ finSeq (ω : M) := mem_finSeq_iff.2 ⟨_, ω_succ_closed hv.2.1, hv.2.2.1⟩
  obtain ⟨E, hEp, hE⟩ := h.exists_family hv.1 htf hn
  have hEI : ∀ C ∈ E, C ∈ IB p X := fun C hC => by
    obtain ⟨-, s', -, t', -, k', hv', -, -, -, rfl⟩ := (hE C).1 hC
    exact h.cond_mem_IB hv'
  suffices hxE : x ∈ ⋃ˢ E by
    obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.1 hxE
    obtain ⟨-, s', hs', t', ht', k', hv', hss, htt, hcom, rfl⟩ := (hE C).1 hC
    exact ⟨s', hs', t', ht', k', hss, htt, hv', hxC, hcom⟩
  by_contra hxE
  -- pass to the part of the condition that is not covered
  have hB := IB.sdiff h.hX (h.cond_mem_IB hv) (IB.sUnion h.hX hEp hEI)
  obtain ⟨s₁, hs₁, t₁, hss₁, htt₁, hv₁, hc₁⟩ := hv.exists_shrink
    ((h.hY _).2 ⟨hB, ne_empty_iff.2 ⟨x, mem_sdiff_iff.2 ⟨hx, hxE⟩⟩⟩) fun y hy =>
        (mem_sdiff_iff.1 hy).1
  have ht₁f : t₁ ∈ finSeq (ω : M) := mem_finSeq_iff.2 ⟨_, ω_succ_closed hv₁.2.1, hv₁.2.2.1⟩
  obtain ⟨s₂, hs₂, hss₂, t₂, ht₂, htt₂, hcom⟩ := h.exists_dense_member hM hAD hDC hs₁ ht₁f hn
  obtain ⟨s₃, hs₃, hss₃, k₃, hv₃, hc₃⟩ := hv₁.exists_long h.alpha.nonempty hs₂ hss₂ ht₂ htt₂
  -- the condition reached belongs to the family, but it is disjoint from its union
  obtain ⟨y, hy⟩ := ne_empty_iff.1 ((h.hY _).1 hv₃.cond_mem).2
  refine (mem_sdiff_iff.1 (hc₁ ▸ hc₃ y hy)).2 (mem_sUnion_iff.2 ⟨_, (hE _).2 ⟨mem_power_iff.2
    (IB.sub (h.cond_mem_IB hv₃)), s₃, hs₃, t₂, ht₂, k₃, hv₃,
        subset_trans hss₁ (subset_trans hss₂ hss₃),
    subset_trans htt₁ htt₂, hcom.mono_left hss₃, rfl⟩, hy⟩)

end IsLocal

end ADPlus
