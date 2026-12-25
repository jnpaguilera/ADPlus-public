import ADPlus.Woodin
import ADPlus.BorelFamily
import ADPlus.CodeAbsoluteness
import ADPlus.Cofinality

/-!
# Sets with a definable code, and the discharged hypotheses

* `IB.of_code`: a set of reals with an official `∞`-Borel code in `OD p` belongs to `IB p (ω ^ ω)`.
* `ADReal.loc_four`, `ADReal.exists_local_code`, `ADReal.exists_cut_cof_omega`: Lemma `loc`(4) and
  Lemma `cf` of the manuscript without background hypotheses. `ADReal.isInfBorel` replaces the
  hypotheses about `∞`-Borel sets in the `conditional` versions of these theorems.
* `ADReal.exists_real_mem_IB`: every set of reals in `RealOD q` belongs to `IB ⟨q, r⟩ (ω ^ ω)` for
some real `r`. -/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

lemma reals_mem_OD (p : M) : (ω : M) ^ (ω : M) ∈ OD p :=
  (OD.isDefClosed p).mem_of_unique (P := fun y => y = (ω : M) ^ (ω : M)) (by kdefinability)
      rfl fun _ h => h

instance isChild_kdefinable {K : Set M} : KDef₃ K (IsChild : M → M → M → Prop) := by
  have : KDef₃ K (fun T s t : M => t ∈ T ∧ IsFunction s ∧ IsFunction t ∧ domain t = succ (domain s)
      ∧
    s = t ↾ (domain s)) := by kdefinability
  exact this.of_iff fun v => isChild_iff

instance truthClause_kdefinable {K : Set M} : KDef₅ K (TruthClause : M → M → M → M → M → Prop) := by
  have h₁ := one_kelem (K := K)
  unfold TruthClause; kdefinability

/-- The evaluation of a definable code is definable. -/
lemma exists_isEval_OD (hM : M ⊨ ZF) {p T l : M} (hT : IsBoolTree T l) (hTp : T ∈ OD p)
    (hlp : l ∈ OD p) :
    ∃ V ∈ OD p, IsEval T l V := by
  have hK := OD.isDefClosed p
  obtain ⟨V₀, hV₀⟩ := exists_isEval hM hT
  obtain ⟨V, hVp, hV⟩ : ∃ V ∈ OD p, ∀ z, z ∈ V ↔ z ∈ T ×ˢ ((ω : M) ^ (ω : M)) ∧
      ∃ E, IsTruthSet T l (kpair.π₂ z) E ∧ kpair.π₁ z ∈ E := by
    have hd : KDef₄ (OD p) (IsTruthSet : M → M → M → M → Prop) := by
      have : KDef₄ (OD p) (fun T l x E : M =>
          E ⊆ T ∧ ∀ s ∈ T, ∀ a, ⟨s, a⟩ₖ ∈ l → TruthClause T x E s a) := by kdefinability
      exact this.of_iff fun v => isTruthSet_iff
    refine hK.sep_mem ?_ (hK.prod_mem hTp (reals_mem_OD p))
    have h₁ : KElem (OD p) T := .of_mem hTp
    have h₂ : KElem (OD p) l := .of_mem hlp
    clear * - hd h₁ h₂; kdefinability
  refine ⟨V, hVp, fun x hx => ?_⟩
  obtain ⟨E, hE, -⟩ := hV₀ x hx
  refine ⟨E, hE, fun s => ?_⟩
  rw [hV, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  exact ⟨fun ⟨_, E', hE', h⟩ => hE'.eq hM hT hE ▸ h, fun h => ⟨⟨hE.1 s h, hx⟩, E, hE, h⟩⟩

/-- One node of a definable code: if the truth sets of its children are generated, so is that of the
node. -/
lemma sec_mem_IB_of_children {p T l V s : M} (hBT : IsBoolTree T l) (hV : IsEval T l V)
    (hTp : T ∈ OD p)
    (hVp : V ∈ OD p) (hsT : s ∈ T) (hch : ∀ t, IsChild T s t → sec V t ∈ IB p ((ω : M) ^ (ω : M))) :
    sec V s ∈ IB p ((ω : M) ^ (ω : M)) := by
  have hRp := reals_mem_OD p
  obtain ⟨⟨⟨γ, w, hγ, hw, hTγ⟩, -, -⟩, -, ⟨Yl, hl⟩, hnode⟩ := id hBT
  obtain rfl := isOmega_iff.1 hw
  have hγo := isOrd_iff.1 hγ
  have hsp : s ∈ OD p := by
    obtain ⟨n, hn, h⟩ := hTγ s hsT
    exact OD.finSeq_mem (fun α hα => ordinal_mem_OD p (hγo.of_mem hα))
        s (mem_finSeq_iff.2 ⟨n, hn, isFunc_iff.1 h⟩)
  obtain ⟨a, -, hsa⟩ := exists_of_mem_function (isFunc_iff.1 hl) s hsT
  have htr : ∀ x ∈ (ω : M) ^ (ω : M),
      (∀ n ∈ (ω : M), ∀ m ∈ (ω : M), a = ⟨n, m⟩ₖ → (x ∈ sec V s ↔ ⟨n, m⟩ₖ ∈ x)) ∧
      (a = ∅ → (x ∈ sec V s ↔ ∃ t, IsChild T s t ∧ x ∉ sec V t)) ∧
      (a = succ ∅ → (x ∈ sec V s ↔ ∃ t, IsChild T s t ∧ x ∈ sec V t)) := fun x hx => by
    obtain ⟨E, hE, hEV⟩ := hV x hx
    have hsec : ∀ t, x ∈ sec V t ↔ t ∈ E := fun t => by rw [mem_sec_iff, and_iff_right hx, hEV]
    simp only [hsec]
    exact (isTruthSet_iff.1 hE).2 s hsT a hsa
  have hsecR : ∀ t, sec V t ⊆ (ω : M) ^ (ω : M) := fun t x hx => (mem_sec_iff.1 hx).1
  rcases hnode s a hsT (app_iff.2 hsa) with ⟨⟨n, m, hb⟩, -⟩ | ⟨hneg, t, ht, htu⟩ | hun
  · obtain ⟨hn, hm, ha⟩ := isBasicLabel_iff.1 hb
    have : sec V s = basicSet ((ω : M) ^ (ω : M)) n m := by
      ext x
      rw [mem_basicSet_iff]
      constructor
      · intro h
        have hx := hsecR s x h
        exact ⟨hx, value_eq hx (((htr x hx).1 n hn m hm ha).1 h)⟩
      · rintro ⟨hx, h⟩
        exact ((htr x hx).1 n hn m hm ha).2 (h ▸ kpair_value_mem hx hn)
    rw [this]; exact IB.basic hRp hn hm
  · have : sec V s = ((ω : M) ^ (ω : M)) \ sec V t := by
      ext x
      rw [mem_sdiff_iff]
      constructor
      · intro h
        have hx := hsecR s x h
        obtain ⟨t', ht', h'⟩ := ((htr x hx).2.1 (isNegLabel_iff.1 hneg)).1 h
        exact ⟨hx, htu t' ht' ▸ h'⟩
      · rintro ⟨hx, h⟩
        exact ((htr x hx).2.1 (isNegLabel_iff.1 hneg)).2 ⟨t, ht, h⟩
    rw [this]; exact IB.compl hRp (hch t ht)
  · obtain ⟨E, hEp, hE⟩ : ∃ E ∈ OD p, ∀ A, A ∈ E ↔ A ∈ ℘ ((ω : M) ^ (ω : M)) ∧ ∃ t, IsChild T s t ∧
      A = sec V t := by
      refine (OD.isDefClosed p).sep_mem ?_ (powerReals_mem (OD.isDefClosed p))
      have h₁ : KElem (OD p) T := .of_mem hTp
      have h₂ : KElem (OD p) V := .of_mem hVp
      have h₃ : KElem (OD p) s := .of_mem hsp
      clear * - h₁ h₂ h₃; kdefinability
    have : sec V s = ⋃ˢ E := by
      ext x
      rw [mem_sUnion_iff]
      constructor
      · intro h
        obtain ⟨t, ht, hxt⟩ := ((htr x (hsecR s x h)).2.2 (isUnionLabel_iff.1 hun)).1 h
        exact ⟨_, (hE _).2 ⟨mem_power_iff.2 (hsecR t), t, ht, rfl⟩, hxt⟩
      · rintro ⟨A, hA, hxA⟩
        obtain ⟨-, t, ht, rfl⟩ := (hE A).1 hA
        exact ((htr x (hsecR t x hxA)).2.2 (isUnionLabel_iff.1 hun)).2 ⟨t, ht, hxA⟩
    rw [this]
    exact IB.sUnion hRp hEp fun A hA => by
      obtain ⟨-, t, ht, rfl⟩ := (hE A).1 hA; exact hch t ht

/-- **A set with a definable code is generated inside `OD p`.** -/
theorem IB.of_code (hM : M ⊨ ZF) {p c B : M} (hcp : c ∈ OD p) (hc : IsBorelCode c)
    (hB : ∀ x, x ∈ B ↔ x ∈ (ω : M) ^ (ω : M) ∧ CodeTrue c x) : B ∈ IB p ((ω : M) ^ (ω : M)) := by
  obtain ⟨T, l, hcT, hBT⟩ := hc
  obtain rfl := isOPair_iff.1 hcT
  obtain ⟨hTp, hlp⟩ := of_kpair_OD hcp
  obtain ⟨V, hVp, hV⟩ := exists_isEval_OD hM hBT hTp hlp
  have hall : ∀ s ∈ T, sec V s ∈ IB p ((ω : M) ^ (ω : M)) := by
    obtain ⟨S, hS⟩ := separation_exists T (fun s => sec V s ∉ IB p ((ω : M) ^ (ω : M)))
        (by clear * -; definability)
    by_contra! hcon
    obtain ⟨s₀, hs₀, hs₀'⟩ := hcon
    obtain ⟨s, hsS, hmin⟩ := child_wf hBT.2.1 (S := S) (fun s hs => ((hS s).1 hs).1)
        ⟨s₀, (hS _).2 ⟨hs₀, hs₀'⟩⟩
    obtain ⟨hsT, hs⟩ := (hS s).1 hsS
    exact hs (sec_mem_IB_of_children hBT hV hTp hVp hsT fun t ht => by
      by_contra h; exact hmin t ((hS t).2 ⟨(isChild_iff.1 ht).1, h⟩) ht)
  rw [← sec_root hM hBT hV hB]
  exact hall ∅ (root_mem hBT)

/-! ### Discharged hypotheses -/

/-- **Lemma `loc`(4)**: every set of reals of `L(D, ℝ)` is `∞`-Borel in `L(D, ℝ)`. -/
theorem ADReal.loc_four {M : Type u} [setLang.Structure M] (hM : M ⊨ ZF) (h : ADReal M) {D R : M}
    (hR : IsReals R)
    {R' E : LReal D R} (hR' : IsReals R') (hE : Sub E R') : IsInfBorel R' E := by
  have : Nonempty M := ⟨D⟩
  have := ToFoundation.models_ZF hM
  have hER : E.val ⊆ (ω : M) ^ (ω : M) := fun x hx => by
    have hx' : (⟨x, InLReal.of_mem E.property hx⟩ : LReal D R) ε R' := hE _ (Inner.rel_iff.2 hx)
    have := LReal.val_isReals hM hR hR' ▸ Inner.rel_iff.1 hx'
    exact isReals_iff.1 hR ▸ this
  have key : ∀ R₀ B : M, R₀ = (ω : M) ^ (ω : M) → B ⊆ (ω : M) ^ (ω : M) → IsInfBorel R₀ B := by
    rintro _ B rfl hB; exact h.isInfBorel hM hB
  exact LReal.isInfBorel hM (h.ad hM) hR hR' (key _ _ (isReals_iff.1 hR) hER)

/-- Every set `H` of reals has an official code that belongs to `L(H, ℝ)` and defines `H` when it is
evaluated in `M`. -/
theorem ADReal.exists_local_code (hM : M ⊨ ZF) (h : ADReal M) {H : M} (hH : H ⊆ (ω : M) ^ (ω : M)) :
    ∃ c, InLReal H ((ω : M) ^ (ω : M)) c ∧ IsBorelCode c ∧
      ∀ x, x ∈ H ↔ x ∈ (ω : M) ^ (ω : M) ∧ CodeTrue c x := by
  let R : M := (ω : M) ^ (ω : M)
  have hR : IsReals R := isReals_iff.2 rfl
  have hN := LReal.models_ZF hM H R
  let R₁ : LReal H R := ⟨R, inLReal_right H R⟩
  have : Nonempty (LReal H R) := ⟨R₁⟩
  have := ToFoundation.models_ZF hN
  have : IsTransClass {x : M | InLReal H R x} := ⟨InLReal.of_mem⟩
  have hR' : IsReals ((ω : LReal H R) ^ (ω : LReal H R)) := isReals_iff.2 rfl
  have hv := LReal.val_isReals hM hR hR'
  obtain ⟨c, hc, hcx⟩ := h.loc_four hM hR hR' (E := ⟨H, inLReal_left H R⟩)
    fun x hx => by rw [Inner.rel_iff, hv]; exact hH _ (Inner.rel_iff.1 hx)
  obtain ⟨hc', hval⟩ := Inner.code_up hM hc
  refine ⟨c.val, c.property, hc', fun x => ?_⟩
  have key : ∀ hx : InLReal H R x, x ε H ↔ x ε R ∧ CodeTrue c.val x := fun hx => by
    have := hcx ⟨x, hx⟩
    rw [Inner.rel_iff, Inner.rel_iff, hv, hval] at this
    exact this
  exact ⟨fun hx => (key ((inLReal_left H R).of_mem hx)).1 hx,
    fun hx => (key ((inLReal_right H R).of_mem hx.1)).2 hx⟩

/-- Every set of reals in `RealOD q` is generated inside `OD ⟨q, r⟩` for some real `r`. -/
theorem ADReal.exists_real_mem_IB (hM : M ⊨ ZF) (h : ADReal M) {q H : M}
    (hK : IsCutClass (RealOD q))
    (hH : H ⊆ (ω : M) ^ (ω : M)) (hHq : H ∈ RealOD q) :
    ∃ r ∈ (ω : M) ^ (ω : M), H ∈ IB ⟨q, r⟩ₖ ((ω : M) ^ (ω : M)) := by
  obtain ⟨c, hcL, hc, hcH⟩ := h.exists_local_code hM hH
  obtain ⟨r, hr, hcr⟩ := hK.inLReal_mem (.of_forall_mem hHq fun x hx => hK.herK_real (hH x hx)) hcL
  exact ⟨r, hr, IB.of_code hM hcr hc hcH⟩

/-- **Lemma `cf`**: the cut of a suitable parameter above any given set has cofinality `ω`. -/
theorem ADReal.exists_cut_cof_omega (hM : M ⊨ ZF) (h : ADReal M) (A : M) :
    ∃ q ρ lam : M, A ∈ OD q ∧ IsCutClass (RealOD q) ∧ IsCut (RealOD q) ρ lam ∧
      ∃ g ∈ lam ^ (ω : M), ∀ β ∈ lam, ∃ n ∈ (ω : M), β ∈ g ‘ n :=
  ADReal.exists_cut_cof_omega_conditional (fun _ hB => h.isInfBorel hM hB) hM h A

end ADPlus
