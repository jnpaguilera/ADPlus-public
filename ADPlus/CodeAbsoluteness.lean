import ADPlus.LocalCodes

/-!
# `∞`-Borel codes of an inner model, evaluated in the universe

Let `K` be a transitive class satisfying ZF. An official `∞`-Borel code in the sense of `K` is an
official code in the sense of `M`, and has the same truth value at every real of `K`
(`Inner.code_up`). No determinacy and no choice is used: the wellfoundedness of the tree in `M`
follows from its rank function in `K`, and the truth set at a real is unique.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M]

namespace Inner

variable {K : Set M} [hK : IsTransClass K]
variable [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Nonempty (Inner K)] [(Inner K)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

lemma isFunction_val {s : Inner K} : IsFunction s ↔ IsFunction s.val := by
  rw [isFunction_iff, isFunction_iff, mem_function_iff', val_range, val_domain]

lemma isChild_val {T s t : Inner K} : IsChild T s t ↔ IsChild T.val s.val t.val := by
  rw [isChild_iff, isChild_iff, isFunction_val, isFunction_val, mem_iff, ← val_inj, ← val_inj,
      val_domain, val_succ,
    val_domain, val_restrict, val_domain]

lemma omega_val {n : M} (hn : n ∈ (ω : M)) : ∃ n' ∈ (ω : Inner K), n'.val = n := by
  have h : n ∈ (ω : Inner K).val := by simpa using hn
  obtain ⟨n, rfl⟩ := exists_val (mem_of_mem_val _ h)
  exact ⟨n, mem_iff.2 h, rfl⟩

/-- A Boolean tree of `K` is a Boolean tree of `M`. Wellfoundedness is upward absolute by the rank
function that exists in `K`. -/
lemma boolTree_up {T l : Inner K} (h : IsBoolTree T l) : IsBoolTree T.val l.val := by
  obtain ⟨⟨⟨γ, w, hγ, hw, hs⟩, ⟨s₀, hs₀⟩, hcl⟩, hwf, ⟨Y, hl⟩, hnode⟩ := h
  obtain rfl := isOmega_iff.1 hw
  refine ⟨⟨⟨γ.val, ω, isOrd_iff.2 (isOrdinal_val_iff.2 (isOrd_iff.1 hγ)), isOmega_iff.2 rfl,
    fun s h => ?_⟩, ⟨s₀.val, mem_iff.1 hs₀⟩, fun s n k r h hd hk hr => ?_⟩, ?_,
    ⟨Y.val, isFunc_iff.2 (mem_function_iff'.1 (isFunc_iff.1 hl))⟩, fun s a h ha => ?_⟩
  · obtain ⟨s, rfl⟩ := exists_val (T.mem_of_mem_val h)
    obtain ⟨n, hn, h⟩ := hs s (mem_iff.2 h)
    exact ⟨n.val, by simpa [mem_iff_mem] using mem_iff.1 hn,
        isFunc_iff.2 (mem_function_iff'.1 (isFunc_iff.1 h))⟩
  · obtain ⟨s, rfl⟩ := exists_val (T.mem_of_mem_val h)
    obtain ⟨hf, rfl⟩ := hasDom_iff.1 hd
    rw [← val_domain] at hk
    obtain ⟨k, rfl⟩ := exists_val (mem_of_mem_val _ hk)
    obtain rfl := isRestr_iff.1 hr
    rw [← val_restrict]
    exact mem_iff.1 (hcl s (domain s) k _ (mem_iff.2 h) (hasDom_iff.2 ⟨isFunction_val.2 hf, rfl⟩)
      (mem_iff.2 hk) (isRestr_iff.2 rfl))
  · obtain ⟨C, hC⟩ := separation_exists (T ×ˢ T) (fun p => ∃ t s, p = ⟨t, s⟩ₖ ∧ s ⊆ t ∧ t ≠ s)
      (by clear * -; definability)
    have hC' : ∀ t s, ⟨t, s⟩ₖ ∈ C ↔ (t ∈ T ∧ s ∈ T) ∧ s ⊆ t ∧ t ≠ s := fun t s => by
      rw [hC, kpair_mem_iff]
      refine and_congr_right' ⟨?_, fun h => ⟨t, s, rfl, h⟩⟩
      rintro ⟨t', s', h, h'⟩
      obtain ⟨rfl, rfl⟩ := kpair_iff.1 h
      exact h'
    obtain ⟨ρ, hρ⟩ := exists_rank (X := T) (E := C) fun S hS hne => by
      obtain ⟨s, hs, h⟩ := hwf S hS hne
      exact ⟨s, hs, fun t ht hts => ((hC' t s).1 hts).2.2 (h t ht ((hC' t s).1 hts).2.1)⟩
    have hρ' := isRankFunction_val hρ
    rintro D hD ⟨d, hd⟩
    obtain ⟨α, ⟨-, ⟨s, hs, rfl⟩, hmin⟩, -⟩ := exists_least_ordinal
      (fun α => ∃ s ∈ D, ρ.val ‘ s = α) (by clear * -; definability)
      ⟨_, (hρ'.2.2 d (hD d hd)).1, d, hd, rfl⟩
    refine ⟨s, hs, fun t ht hst => ?_⟩
    by_contra hne
    refine hmin _ (hρ'.lt (hD s hs) (hD t ht) ?_) ⟨t, ht, rfl⟩
    obtain ⟨s, rfl⟩ := exists_val (T.mem_of_mem_val (hD s hs))
    obtain ⟨t, rfl⟩ := exists_val (T.mem_of_mem_val (hD t ht))
    exact kpair_mem_iff'.1 ((hC' t s).2 ⟨⟨mem_iff.2 (hD _ ht), mem_iff.2 (hD _ hs)⟩,
      Inner.subset_iff.2 hst, fun h => hne (congrArg _ h)⟩)
  · obtain ⟨s, rfl⟩ := exists_val (T.mem_of_mem_val h)
    have ha' := app_iff.1 ha
    obtain ⟨a, rfl⟩ := exists_val (of_kpair (l.mem_of_mem_val ha')).2
    have hchv : ∀ t, IsChild T.val s.val t → ∃ t' : Inner K, t'.val = t := fun t ht =>
      exists_val (T.mem_of_mem_val (isChild_iff.1 ht).1)
    rcases hnode s a (mem_iff.2 h) (app_iff.2 (kpair_mem_iff'.2 ha')) with
      ⟨⟨n, m, hnm⟩, h⟩ | ⟨h, t, ht, hu⟩ | h
    · obtain ⟨hn, hm, rfl⟩ := isBasicLabel_iff.1 hnm
      refine .inl ⟨⟨n.val, m.val, isBasicLabel_iff.2 ⟨by simpa using mem_iff.1 hn,
        by simpa using mem_iff.1 hm, by simp⟩⟩, fun t ht => ?_⟩
      obtain ⟨t, rfl⟩ := hchv t ht
      exact h t (isChild_val.2 ht)
    · obtain rfl := isEmp_iff.1 h
      refine .inr (.inl ⟨isEmp_iff.2 (by simp), t.val, isChild_val.1 ht, fun t' ht' => ?_⟩)
      obtain ⟨t', rfl⟩ := hchv t' ht'
      exact congrArg _ (hu t' (isChild_val.2 ht'))
    · obtain rfl := isUnionLabel_iff.1 h
      exact .inr (.inr (isUnionLabel_iff.2 (by simp)))

/-- A truth set of `K` is a truth set of `M`. -/
lemma truthSet_up {T l x E : Inner K} (h : IsTruthSet T l x E) :
    IsTruthSet T.val l.val x.val E.val := by
  obtain ⟨hE, h⟩ := isTruthSet_iff.1 h
  refine isTruthSet_iff.2 ⟨Inner.subset_iff.1 hE, fun s hs a ha => ?_⟩
  obtain ⟨s, rfl⟩ := exists_val (T.mem_of_mem_val hs)
  obtain ⟨a, rfl⟩ := exists_val (of_kpair (l.mem_of_mem_val ha)).2
  obtain ⟨h₁, h₂, h₃⟩ := h s (mem_iff.2 hs) a (kpair_mem_iff'.2 ha)
  have hex : ∀ P : M → Prop, (∃ t, IsChild T.val s.val t ∧ P t) ↔
      ∃ t : Inner K, IsChild T s t ∧ P t.val := fun P => by
    constructor
    · rintro ⟨t, ht, hP⟩
      obtain ⟨t, rfl⟩ := exists_val (T.mem_of_mem_val (isChild_iff.1 ht).1)
      exact ⟨t, isChild_val.2 ht, hP⟩
    · rintro ⟨t, ht, hP⟩; exact ⟨t.val, isChild_val.1 ht, hP⟩
  refine ⟨fun n hn m hm e => ?_, fun e => ?_, fun e => ?_⟩
  · obtain ⟨n, hn', rfl⟩ := omega_val (K := K) hn
    obtain ⟨m, hm', rfl⟩ := omega_val (K := K) hm
    have := h₁ n hn' m hm' (val_inj.1 (by simpa using e))
    rwa [mem_iff, kpair_mem_iff'] at this
  · rw [← mem_iff, h₂ (val_inj.1 (by simpa using e)), hex (fun t => t ∉ E.val)]
    simp only [mem_iff]
  · rw [← mem_iff, h₃ (val_inj.1 (by simpa using e)), hex (fun t => t ∈ E.val)]
    simp only [mem_iff]

/-- An official code of `K` is an official code of `M`, with the same value at every real of `K`. -/
theorem code_up (hM : M ⊨ ZF) {c : Inner K} (hc : IsBorelCode c) :
    IsBorelCode c.val ∧ ∀ x : Inner K, CodeTrue c x ↔ CodeTrue c.val x.val := by
  obtain ⟨T, l, hp, hT⟩ := hc
  obtain rfl := isOPair_iff.1 hp
  have hT' := boolTree_up hT
  refine ⟨⟨T.val, l.val, isOPair_iff.2 (by simp), hT'⟩, fun x => ?_⟩
  constructor
  · rintro ⟨T', l', E, z, hp', hE, hz, hzE⟩
    obtain ⟨rfl, rfl⟩ := kpair_iff.1 (isOPair_iff.1 hp')
    obtain rfl := isEmp_iff.1 hz
    exact ⟨_, _, E.val, ∅, isOPair_iff.2 (by simp), truthSet_up hE, isEmp_iff.2 rfl,
      by simpa [mem_iff_mem] using mem_iff.1 hzE⟩
  · rintro ⟨T', l', E', z, hp', hE', hz, hzE⟩
    obtain ⟨rfl, rfl⟩ := (by simpa using isOPair_iff.1 hp' : T.val = T' ∧ l.val = l')
    obtain rfl := isEmp_iff.1 hz
    obtain ⟨E, hE⟩ := exists_truthSet hT x
    obtain rfl := IsTruthSet.eq hM hT' hE' (truthSet_up hE)
    exact ⟨T, l, E, ∅, isOPair_iff.2 rfl, hE, isEmp_iff.2 rfl,
        mem_iff.2 (by simpa [mem_iff_mem] using hzE)⟩

end Inner

/-- **A local code that is correct in `M`**, conditional on `InfBorelExistence`: under `AD_ℝ` every
set `H` of reals has an official code that belongs to `L(H, ℝ)` and defines `H` when it is evaluated
in `M`. This is the form used in the manuscript's Lemma `strategytransfer`.
`ADReal.exists_local_code` is the same theorem without the hypothesis. -/
theorem ADReal.exists_local_code_conditional (hBorel : InfBorelExistence.{u}) (hM : M ⊨ ZF)
    (h : ADReal M) {H R : M}
    (hR : IsReals R) (hH : Sub H R) :
    ∃ c, InLReal H R c ∧ IsBorelCode c ∧ ∀ x, x ε H ↔ x ε R ∧ CodeTrue c x := by
  have : Nonempty M := ⟨H⟩
  have := ToFoundation.models_ZF hM
  have hN := LReal.models_ZF hM H R
  let R₁ : LReal H R := ⟨R, inLReal_right H R⟩
  have : Nonempty (LReal H R) := ⟨R₁⟩
  have := ToFoundation.models_ZF hN
  have : IsTransClass {x : M | InLReal H R x} := ⟨InLReal.of_mem⟩
  have hR' : IsReals ((ω : LReal H R) ^ (ω : LReal H R)) := isReals_iff.2 rfl
  have hv := LReal.val_isReals hM hR hR'
  obtain ⟨c, hc, hcx⟩ := h.loc_four_conditional hBorel hM hR hR' (E := ⟨H, inLReal_left H R⟩)
    fun x hx => by rw [Inner.rel_iff, hv]; exact hH _ (Inner.rel_iff.1 hx)
  obtain ⟨hc', hval⟩ := Inner.code_up hM hc
  refine ⟨c.val, c.property, hc', fun x => ?_⟩
  have key : ∀ hx : InLReal H R x, x ε H ↔ x ε R ∧ CodeTrue c.val x := fun hx => by
    have := hcx ⟨x, hx⟩
    rw [Inner.rel_iff, Inner.rel_iff, hv, hval] at this
    exact this
  exact ⟨fun hx => (key ((inLReal_left H R).of_mem hx)).1 hx,
    fun hx => (key ((inLReal_right H R).of_mem hx.1)).2 hx⟩

end ADPlus
