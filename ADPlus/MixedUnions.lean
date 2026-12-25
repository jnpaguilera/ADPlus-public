import ADPlus.RepresentationAtCut

/-!
# Mixed unions and closure under finite intersections and real quantifiers

* `onCone_index_mem`: if countably many sets are in `K`, the set of `i` with `R i u` is in `OD⟨q,u⟩`
  for all `u` in a cone.
* `IsPt.union_mem`: the union of a set reducible to `A` and a set in `K` is reducible to `A`.
* `IsPt.inter_mem`, `IsPt.inter_wle`, `IsPt.forall_real`: the dual closure properties. -/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {K : Set M}

/-! ### Definition by cases on a clopen condition -/

/-- A function given by two continuous functions and a clopen condition is continuous. -/
lemma ContFn.ite {D : M → Prop} [DecidablePred D] {L L' : M → M}
    (hD : ∀ p ∈ (ω : M) ^ (ω : M), ∃ k ∈ (ω : M), ∀ q ∈ (ω : M) ^ (ω : M), q ↾ k = p ↾ k →
      (D q ↔ D p)) (h : ContFn L) (h' : ContFn L') : ContFn (fun x => if D x then L x else L' x) :=
  ⟨fun x hx => by split_ifs; exacts [h.mem x hx, h'.mem x hx], fun p hp n hn => by
    obtain ⟨k, hk, hkD⟩ := hD p hp
    obtain ⟨l, hl, hlL⟩ := h.cont p hp n hn
    obtain ⟨l', hl', hlL'⟩ := h'.cont p hp n hn
    obtain ⟨m, hm, h₁, h₂⟩ := max_ω hk hl
    obtain ⟨m', hm', h₃, h₄⟩ := max_ω hm hl'
    refine ⟨m', hm', fun q hq hqp => ?_⟩
    have e₁ := restrict_eq_of_subset hqp (subset_trans h₁ h₃)
    have e₂ := restrict_eq_of_subset hqp (subset_trans h₂ h₃)
    have e₃ := restrict_eq_of_subset hqp h₄
    by_cases hDp : D p
    · rw [ite_eq_left hDp, ite_eq_left ((hkD q hq e₁).2 hDp)]; exact hlL q hq e₂
    · rw [ite_eq_right hDp, ite_eq_right fun hDq => hDp ((hkD q hq e₁).1 hDq)]; exact hlL' q hq e₃⟩

/-- Reducibility by cases on a digit of a continuous function `H`. -/
lemma wle_of_digit {B X m v : M} {H L L' : M → M} (hH : ContFn H) (hL : ContFn L) (hL' : ContFn L')
    (hHd : ℒₛₑₜ-function₁ H) (hLd : ℒₛₑₜ-function₁ L) (hLd' : ℒₛₑₜ-function₁ L') (hm : m ∈ (ω : M))
    (hX : ∀ x, x ∈ X ↔ x ∈ (ω : M) ^ (ω : M) ∧
      (((H x) ‘ m = v ∧ L x ∈ B) ∨ ((H x) ‘ m ≠ v ∧ L' x ∈ B))) : WLE X B := by
  classical
  refine (ContFn.ite (D := fun x => (H x) ‘ m = v) (fun p hp => ?_) hL hL').wle ?_ fun x => ?_
  · obtain ⟨k, hk, h⟩ := hH.cont p hp m hm
    exact ⟨k, hk, fun q hq hqp => by rw [h q hq hqp]⟩
  · change ℒₛₑₜ-relation (fun y x : M => y = if (H x) ‘ m = v then L x else L' x)
    simp only [eq_ite_iff]; clear * - hHd hLd hLd'; definability
  · rw [hX]
    refine and_congr_right fun _ => ?_
    by_cases hD : (H x) ‘ m = v
    · simp [hD]
    · simp [hD]

/-! ### Countably many sets in `K` and a cone -/

/-- If the sets `{u : R i u}`, `i ∈ ω`, are in `RealOD q`, then on a cone of `u` the set of all `i`
with `R i u` is in `OD⟨q,u⟩`. -/
theorem onCone_index_mem {q F ρ lam : M} (h : IsCut (RealOD q) ρ lam) (hK : IsCutClass (RealOD q))
    (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) (hcf : UncountableCof lam) (hF : F ∈ OD q)
    (R : M → M → Prop) (hR : ℒₛₑₜ-relation R)
    (hRK : ∀ i ∈ (ω : M), ∀ S, (∀ u, u ∈ S ↔ u ∈ (ω : M) ^ (ω : M) ∧ R i u) → S ∈ RealOD q) :
    OnCone F fun u => ∀ T, (∀ i, i ∈ T ↔ i ∈ (ω : M) ∧ R i u) → T ∈ OD ⟨q, u⟩ₖ := by
  obtain ⟨V, hV⟩ := separation_exists ((ω : M) ×ˢ ((ω : M) ^ (ω : M)))
    (fun p => R (kpair.π₁ p) (kpair.π₂ p)) (by clear * - hR; definability)
  have hsd : ℒₛₑₜ-function₁ (sec V) := by clear * -; definability
  obtain ⟨Y, hY⟩ := replacement_exists (ω : M) (sec V) hsd
  obtain ⟨f, hf, hfr⟩ := exists_graph (X := (ω : M)) (Y := Y) (sec V) hsd
    fun x hx => (hY _).2 ⟨x, hx, rfl⟩
  have hv : ∀ i ∈ (ω : M), ∀ u, u ∈ f ‘ i ↔ u ∈ (ω : M) ^ (ω : M) ∧ R i u := fun i hi u => by
    rw [value_eq hf ((hfr _ _).2 ⟨hi, rfl⟩), mem_sec_iff, hV, kpair_mem_iff]
    simp only [kpair.π₁_kpair, kpair.π₂_kpair]; tauto
  have hfK := h.seq_mem' hK hM hAD hDC hcf (IsFunction.of_mem hf) (domain_eq_of_mem_function hf)
    fun i hi => ⟨fun u hu => ((hv i hi u).1 hu).1, hRK i hi _ (hv i hi)⟩
  obtain ⟨r, hr, h'⟩ := onCone_mem_OD hF hfK
  refine ⟨r, hr, fun u hu hru T hT => ?_⟩
  have hfO := h' u hu hru
  obtain ⟨-, huO⟩ := of_kpair_OD (self_mem_OD (⟨q, u⟩ₖ : M))
  have key : ∀ i, i ∈ T ↔ i ∈ (ω : M) ∧ u ∈ f ‘ i := fun i => by
    rw [hT]; exact and_congr_right fun hi => by rw [hv i hi, and_iff_right hu]
  exact (OD.isDefClosed (⟨q, u⟩ₖ : M)).mem_of_unique
    (P := fun T => ∀ i, i ∈ T ↔ i ∈ (ω : M) ∧ u ∈ f ‘ i) (by clear * - hfO huO; kdefinability) key
      fun T' h' => by ext i; rw [h', key]

/-- The characteristic function of a subset of `ω` in `OD p` is in `OD p`. -/
lemma exists_char {p T : M} (hT : T ∈ OD p) : ∃ χ ∈ OD p, χ ∈ (ω : M) ^ (ω : M) ∧
    ∀ i ∈ (ω : M), (i ∈ T ∧ χ ‘ i = 1) ∨ (i ∉ T ∧ χ ‘ i = 0) := by
  classical
  obtain ⟨χ, hχ, hχr⟩ := exists_graph (X := (ω : M)) (Y := (ω : M))
      (fun i => if i ∈ T then 1 else 0)
    (by
      change ℒₛₑₜ-relation (fun y i : M => y = if i ∈ T then 1 else 0)
      simp only [eq_ite_iff]; clear * -; definability) fun i _ => by split_ifs <;> simp
  have hv : ∀ i ∈ (ω : M), (i ∈ T ∧ χ ‘ i = 1) ∨ (i ∉ T ∧ χ ‘ i = 0) := fun i hi => by
    rw [value_eq hχ ((hχr _ _).2 ⟨hi, rfl⟩)]; by_cases h : i ∈ T <;> simp [h]
  refine ⟨χ, (OD.isDefClosed p).mem_of_unique (P := fun χ => χ ∈ (ω : M) ^ (ω : M) ∧
    ∀ i ∈ (ω : M), (i ∈ T ∧ χ ‘ i = 1) ∨ (i ∉ T ∧ χ ‘ i = 0)) (by clear * - hT; kdefinability)
      ⟨hχ, hv⟩ fun χ' ⟨h₁, h₂⟩ => play_ext h₁ hχ fun i hi => ?_, hχ, hv⟩
  rcases h₂ i hi with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ <;> rcases hv i hi with ⟨h₅, h₆⟩ | ⟨h₅, h₆⟩
  exacts [h₄.trans h₆.symm, absurd h₃ h₅, absurd h₅ h₃, h₄.trans h₆.symm]

/-! ### Mixed unions -/

/-- `z` codes a real `x` and the characteristic function of the trace of `V` at `x`; the trace of
`A` at `x` is not in `OD⟨q,x⟩`, but `z` is. -/
def GoodCode (q j F V A z : M) : Prop := ∃ x ∈ (ω : M) ^ (ω : M), ∃ χ ∈ (ω : M) ^ (ω : M),
  z = rpair j x χ ∧ (∀ i ∈ (ω : M), (rev F i x ∈ V ∧ χ ‘ i = 1) ∨ (rev F i x ∉ V ∧ χ ‘ i = 0)) ∧
    trace F A x ∉ OD ⟨q, x⟩ₖ ∧ z ∈ OD ⟨q, x⟩ₖ

lemma goodCode_definable (q j F V A : M) : ℒₛₑₜ-predicate (GoodCode q j F V A) := by
  unfold GoodCode; definability

section MixedUnions
variable {q j c F ρ lam A : M} (hA : IsPt (RealOD q) ρ lam A) (hK : IsCutClass (RealOD q))
  (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) (hcf : UncountableCof lam) (hd : IsDegSys j c F)
  (hj : j ∈ OD q) (hc : c ∈ OD q) (hF : F ∈ OD q)

include hA in
lemma IsPt.self_not_mem : A ∉ RealOD q := fun h => by
  have := (hA.cut.mem_iff A hA.sub).1 h
  rw [hA.rk] at this; exact mem_irrefl _ this

include hA hM hAD hDC hd hj hc hF in
/-- Good codes exist in every cone. -/
lemma cofinal_goodCode {V : M} (hV : V ∈ RealOD q) : Cofinal F (GoodCode q j F V A) := by
  intro s hs
  obtain ⟨x, hx, hsx, h₁, h₂⟩ := IsDegSys.exists_of_cofinal
    (hd.cofinal_of_onCone (P := fun x => RLe F s x) ⟨s, hs, fun _ _ h => h⟩)
    (hd.cone_and (hd.trace_not_mem hM hAD hDC hF hc hA.sub hA.self_not_mem) (onCone_mem_OD hF hV))
  have hOD := OD.isDefClosed (⟨q, x⟩ₖ : M)
  obtain ⟨hq, hxO⟩ := of_kpair_OD (self_mem_OD (⟨q, x⟩ₖ : M))
  have hVx : trace F V x ∈ OD (⟨q, x⟩ₖ : M) := hOD.fun_mem
    (f := fun v => trace (v 0) (v 1) (v 2)) (v := ![F, V, x]) (by kdefinability)
    (by simp [Fin.forall_fin_succ, OD.subset_of_mem hq hF, h₂, hxO])
  obtain ⟨χ, hχO, hχ, hv⟩ := exists_char hVx
  have hz := rpair_mem hd.coding hx hχ
  refine ⟨_, hz, hd.trans hz hsx (hd.le_rpair hx hχ).1, x, hx, χ, hχ, rfl, fun i hi => ?_, h₁, ?_⟩
  · simpa [mem_trace_iff, hi] using hv i hi
  · exact hOD.fun_mem (f := fun v => rpair (v 0) (v 1) (v 2)) (v := ![j, x, χ]) (by kdefinability)
      (by simp [Fin.forall_fin_succ, OD.subset_of_mem hq hj, hxO, hχO])

include hA hK hM hAD hDC hcf hd hj hc hF in
/-- The main step. The complement of `A` is not the union of a set `V ∈ K` and a nonempty set
`W` reducible to `A`. -/
theorem IsPt.not_union {V W w₀ : M} (hV : V ∈ RealOD q) (hW : WLE W A) (hw₀ : w₀ ∈ W)
    (hVW : ∀ x ∈ (ω : M) ^ (ω : M), (x ∉ A ↔ x ∈ V ∨ x ∈ W)) : False := by
  obtain ⟨t, ht, hP⟩ := hd.exists_pointed hM hAD (GoodCode q j F V A) (goodCode_definable ..)
    (cofinal_goodCode hA hM hAD hDC hd hj hc hF hV)
  -- `z(u) = LII c t u` codes `x(u)` and the trace of `V` at `x(u)`
  have hzd : ℒₛₑₜ-function₁ (LII c t) := by clear * -; definability
  have hz : ContFn (LII c t) := (ContFn.const ht).LII hd.seq ContFn.id (by clear * -; definability)
  have hx₀ : ContFn (fun u => nth j (LII c t u) 0) := (ContFn.nth hd.coding zero_mem_ω).comp hz hzd
  have hx₁ : ContFn (fun u => nth j (LII c t u) 1) := (ContFn.nth hd.coding one_mem_ω).comp hz hzd
  have hxd₀ : ℒₛₑₜ-function₁ (fun u => nth j (LII c t u) 0) := by clear * -; definability
  have hxd₁ : ℒₛₑₜ-function₁ (fun u => nth j (LII c t u) 1) := by clear * -; definability
  have hcode : ∀ u ∈ (ω : M) ^ (ω : M), (∀ i ∈ (ω : M),
      (rev F i (nth j (LII c t u) 0) ∈ V ↔ (nth j (LII c t u) 1) ‘ i = 1)) ∧
      trace F A (nth j (LII c t u) 0) ∉ OD ⟨q, nth j (LII c t u) 0⟩ₖ ∧
      LII c t u ∈ OD ⟨q, nth j (LII c t u) 0⟩ₖ := fun u hu => by
    obtain ⟨-, ⟨x, hx, χ, hχ, he, h₁, h₂, h₃⟩, -⟩ := hP u hu
    have e₀ : nth j (LII c t u) 0 = x := by rw [he, nth_rpair₀ hd.coding hx hχ]
    have e₁ : nth j (LII c t u) 1 = χ := by rw [he, nth_rpair₁ hd.coding hx hχ]
    rw [e₀, e₁]
    refine ⟨fun i hi => ?_, h₂, h₃⟩
    rcases h₁ i hi with ⟨h₄, h₅⟩ | ⟨h₄, h₅⟩
    · simp [h₄, h₅]
    · simp [h₄, h₅, FFL.FirstOrder.SetTheory.one_ne_zero.symm]
  -- the sets `{u : F_i(x(u)) ∈ A}` are in `K`
  have hE : ∀ i ∈ (ω : M), ∀ S, (∀ u, u ∈ S ↔ u ∈ (ω : M) ^ (ω : M) ∧
      rev F i (nth j (LII c t u) 0) ∈ A) → S ∈ RealOD q := fun i hi S hS => by
    have hSs : S ⊆ (ω : M) ^ (ω : M) := fun u hu => ((hS u).1 hu).1
    have hL := (hd.cont i hi).comp hx₀ hxd₀
    have hLd : ℒₛₑₜ-function₁ (fun u => rev F i (nth j (LII c t u) 0)) := by
      clear * -; definability
    refine (hA.mem_iff hM hAD hDC hSs).2 ⟨hL.wle hLd hS, ?_⟩
    have hc' : WLE (((ω : M) ^ (ω : M)) \ S) A := by
      refine (wle_of_digit (m := i) (v := 1) hx₁ (ContFn.const (hW.subset w₀ hw₀)) hL hxd₁
        (by clear * -; definability) hLd hi fun u => ?_).trans hW
      rw [mem_sdiff_iff]
      refine and_congr_right fun hu => ?_
      have h₁ := (hcode u hu).1 i hi
      have h₂ := hVW _ (hL.mem u hu)
      rw [hS, and_iff_right hu, h₂, h₁]
      by_cases h₃ : (nth j (LII c t u) 1) ‘ i = 1 <;> simp [h₃, hw₀]
    have := hc'.compl
    rwa [sdiff_sdiff_reals hSs] at this
  obtain ⟨r, hr, h'⟩ := onCone_index_mem hA.cut hK hM hAD hDC hcf hF
    (fun i u => rev F i (nth j (LII c t u) 0) ∈ A) (by clear * -; definability) hE
  -- at `u = r` the trace of `A` at `x(u)` is in `OD⟨q,u⟩ ⊆ OD⟨q,z(u)⟩ ⊆ OD⟨q,x(u)⟩`
  obtain ⟨-, h₂, h₃⟩ := hcode r hr
  obtain ⟨-, -, hrz⟩ := hP r hr
  have h₄ := OD_mono_RLe hF hrz (h' r hr (hd.refl hr) _ fun i => mem_trace_iff)
  exact h₂ (OD.subset_of_mem ((OD.isDefClosed _).kpair_mem (of_kpair_OD (self_mem_OD _)).1 h₃) h₄)

include hA hK hM hAD hDC hcf hd hj hc hF in
/-- The union of a set reducible to `A` and a set in `K` is reducible to `A`. -/
theorem IsPt.union_mem {X Y : M} (hX : WLE X A) (hY : Y ⊆ (ω : M) ^ (ω : M)) (hYK : Y ∈ RealOD q) :
    WLE (X ∪ Y) A := by
  by_contra hcon
  have hXY : X ∪ Y ⊆ (ω : M) ^ (ω : M) := fun x hx =>
    (mem_union_iff.1 hx).elim (hX.subset x) (hY x)
  obtain ⟨g, hg, hgc, hgA⟩ := wadgeLE_iff.1 (hA.wle_compl hM hAD hXY hcon)
  obtain ⟨V, hV⟩ := separation_exists ((ω : M) ^ (ω : M)) (fun x => g ‘ x ∈ Y)
    (by clear * -; definability)
  obtain ⟨W, hW⟩ := separation_exists ((ω : M) ^ (ω : M)) (fun x => g ‘ x ∈ X)
    (by clear * -; definability)
  have hVK : V ∈ RealOD q := hK.wle_mem (wadgeLE_iff.2 ⟨g, hg, hgc, hV⟩) hYK
  have hWX : WLE W X := wadgeLE_iff.2 ⟨g, hg, hgc, hW⟩
  have hWA : WLE W A := hWX.trans hX
  have hVW : ∀ x ∈ (ω : M) ^ (ω : M), (x ∉ A ↔ x ∈ V ∨ x ∈ W) := fun x hx => by
    have := hgA x
    rw [mem_sdiff_iff, and_iff_right hx, and_iff_right hx, mem_union_iff] at this
    rw [this, hV, hW, and_iff_right hx, and_iff_right hx, or_comm]
  by_cases hne : ∃ w, w ∈ W
  · obtain ⟨w₀, hw₀⟩ := hne
    exact hA.not_union hK hM hAD hDC hcf hd hj hc hF hVK hWA hw₀ hVW
  · -- otherwise the complement of `A` is in `K`
    push Not at hne
    refine hA.self_not_mem ?_
    have : V = ((ω : M) ^ (ω : M)) \ A := by
      ext x
      rw [mem_sdiff_iff]
      constructor
      · intro hx
        have hxR := ((hV x).1 hx).1
        exact ⟨hxR, (hVW x hxR).2 (.inl hx)⟩
      · rintro ⟨hx, hxA⟩; exact ((hVW x hx).1 hxA).resolve_right (hne x)
    have h₁ := hK.compl_mem (this ▸ hVK)
    rwa [sdiff_sdiff_reals hA.sub] at h₁

include hA hK hM hAD hDC hcf hd hj hc hF in
/-- The dual of `IsPt.union_mem`: the intersection of a set reducible to `A` and a set in `K` is
reducible to `A`.
-/
theorem IsPt.inter_mem {X Y : M} (hX : WLE X A) (hY : Y ⊆ (ω : M) ^ (ω : M)) (hYK : Y ∈ RealOD q) :
    WLE (X ∩ Y) A := by
  have h := ((hA.compl hM hAD hDC).union_mem hK hM hAD hDC hcf hd hj hc hF hX.compl
    (sdiff_subset_reals Y) (hK.compl_mem hYK)).compl
  rw [sdiff_sdiff_reals hA.sub] at h
  convert h using 1
  ext x
  simp only [mem_inter_iff, mem_sdiff_iff, mem_union_iff]
  constructor
  · rintro ⟨h₁, h₂⟩; exact ⟨hY x h₂, fun h => h.elim (fun h => h.2 h₁) fun h => h.2 h₂⟩
  · rintro ⟨hx, h'⟩
    exact ⟨by by_contra h₁; exact h' (.inl ⟨hx, h₁⟩), by by_contra h₁; exact h' (.inr ⟨hx, h₁⟩)⟩

end MixedUnions

/-! ### Closure properties of the two pointclasses -/

namespace IsPt
variable {ρ lam A j : M} (h : IsPt K ρ lam A) (hK : IsCutClass K) (hM : M ⊨ ZF) (hAD : AD M)
  (hDC : DCReal M) (hsep : SepProp K (((ω : M) ^ (ω : M)) \ A)) (hj : IsCoding j) (hjK : j ∈ K)
include h hK hM hAD hDC hsep hj hjK

/-- `Γ̌` is closed under binary unions, by one real quantifier. -/
theorem union_compl_wle {X Y : M} (hX : WLE X (((ω : M) ^ (ω : M)) \ A))
    (hY : WLE Y (((ω : M) ^ (ω : M)) \ A)) : WLE (X ∪ Y) (((ω : M) ^ (ω : M)) \ A) := by
  obtain ⟨f, hf, hfc, hfX⟩ := wadgeLE_iff.1 hX
  obtain ⟨g, hg, hgc, hgY⟩ := wadgeLE_iff.1 hY
  -- the first digit of `y` decides between `X` and `Y`
  obtain ⟨W, hW⟩ := separation_exists ((ω : M) ^ (ω : M)) (fun w =>
    ((nth j w 1) ‘ 0 = 0 ∧ f ‘ (nth j w 0) ∈ ((ω : M) ^ (ω : M)) \ A) ∨
    ((nth j w 1) ‘ 0 ≠ 0 ∧ g ‘ (nth j w 0) ∈ ((ω : M) ^ (ω : M)) \ A)) (by
      clear * -; refine .or (.and ?_ ?_) (.and ?_ ?_) <;> definability)
  have hn₀ := ContFn.nth hj (zero_mem_ω (V := M))
  have hn₁ := ContFn.nth hj (one_mem_ω (V := M))
  have hd₀ : ℒₛₑₜ-function₁ (fun w : M => nth j w 0) := by clear * -; definability
  have hWA : WLE W (((ω : M) ^ (ω : M)) \ A) := wle_of_digit hn₁
    (ContFn.comp (L' := fun x => f ‘ x) ⟨fun x hx => value_mem hf hx, hfc⟩ hn₀ hd₀)
    (ContFn.comp (L' := fun x => g ‘ x) ⟨fun x hx => value_mem hg hx, hgc⟩ hn₀ hd₀)
    (by clear * -; definability) (by clear * -; definability) (by clear * -; definability)
    zero_mem_ω hW
  have hconst : ∀ n ∈ (ω : M), ∃ y ∈ (ω : M) ^ (ω : M), y ‘ 0 = n := fun n hn => by
    obtain ⟨y, hy, hyr⟩ := exists_graph (X := (ω : M)) (Y := (ω : M)) (fun _ => n) (by definability)
      fun _ _ => hn
    exact ⟨y, hy, value_eq hy ((hyr _ _).2 ⟨zero_mem_ω, rfl⟩)⟩
  refine h.exists_real hK hM hAD hDC hsep hj hjK hWA fun x => ?_
  rw [mem_union_iff]
  constructor
  · rintro (hx | hx)
    · obtain ⟨hxR, hx⟩ := (hfX x).1 hx
      obtain ⟨y, hy, hy0⟩ := hconst 0 zero_mem_ω
      refine ⟨hxR, y, hy, (hW _).2 ⟨rpair_mem hj hxR hy, .inl ?_⟩⟩
      rw [nth_rpair₀ hj hxR hy, nth_rpair₁ hj hxR hy]; exact ⟨hy0, hx⟩
    · obtain ⟨hxR, hx⟩ := (hgY x).1 hx
      obtain ⟨y, hy, hy0⟩ := hconst 1 one_mem_ω
      refine ⟨hxR, y, hy, (hW _).2 ⟨rpair_mem hj hxR hy, .inr ?_⟩⟩
      rw [nth_rpair₀ hj hxR hy, nth_rpair₁ hj hxR hy]
      exact ⟨by rw [hy0]; exact FFL.FirstOrder.SetTheory.one_ne_zero, hx⟩
  · rintro ⟨hxR, y, hy, hw⟩
    have := ((hW _).1 hw).2
    rw [nth_rpair₀ hj hxR hy] at this
    rcases this with ⟨-, h'⟩ | ⟨-, h'⟩
    exacts [.inl ((hfX x).2 ⟨hxR, h'⟩), .inr ((hgY x).2 ⟨hxR, h'⟩)]

/-- `Γ` is closed under binary intersections. -/
theorem inter_wle {X Y : M} (hX : WLE X A) (hY : WLE Y A) : WLE (X ∩ Y) A := by
  have h' := (h.union_compl_wle hK hM hAD hDC hsep hj hjK hX.compl hY.compl).compl
  rw [sdiff_sdiff_reals h.sub] at h'
  convert h' using 1
  ext x
  simp only [mem_inter_iff, mem_sdiff_iff, mem_union_iff]
  constructor
  · rintro ⟨h₁, h₂⟩; exact ⟨hX.subset x h₁, fun h => h.elim (fun h => h.2 h₁) fun h => h.2 h₂⟩
  · rintro ⟨hx, h'⟩
    exact ⟨by by_contra h₁; exact h' (.inl ⟨hx, h₁⟩), by by_contra h₁; exact h' (.inr ⟨hx, h₁⟩)⟩

/-- `Γ` is closed under universal quantifiers over the reals. -/
theorem forall_real {W U : M} (hW : WLE W A) (hU : ∀ y, y ∈ U ↔ y ∈ (ω : M) ^ (ω : M) ∧
    ∀ z ∈ (ω : M) ^ (ω : M), rpair j y z ∈ W) : WLE U A := by
  have h' := (h.exists_real hK hM hAD hDC hsep hj hjK (U := ((ω : M) ^ (ω : M)) \ U) hW.compl
    fun y => by
      rw [mem_sdiff_iff, hU]
      refine and_congr_right fun hy => ?_
      simp only [hy, true_and, mem_sdiff_iff]; push Not
      exact exists_congr fun z => and_congr_right fun hz =>
        (and_iff_right (rpair_mem hj hy hz)).symm).compl
  rwa [sdiff_sdiff_reals h.sub, sdiff_sdiff_reals fun y hy => ((hU y).1 hy).1] at h'

end IsPt
end ADPlus
