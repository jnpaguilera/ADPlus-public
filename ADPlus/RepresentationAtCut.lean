import ADPlus.TraceDefinability

/-!
# Representations of all sets reducible to `A`

* `IsAdd.succ_mem`: `κ` is a limit ordinal.
* `IsAdd.exists_rep_rel`: a union over `κ`, given by a definable relation, has a representation.
* `IsPt.exists_rep`: every set reducible to `A` has a representation.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {K : Set M}

instance OD.definable : ℒₛₑₜ-relation[M] (fun p x : M => x ∈ OD p) :=
  KDef.definable (OD.kdefinable (K := (∅ : Set M)))

/-! ### `κ` is a limit ordinal -/

/-- **`κ` is a limit ordinal**: a family of length `α + 1` is a family of length `α` and one more
set. -/
theorem IsAdd.succ_mem {κ : M} (hκ : IsAdd K κ) (hK : IsCutClass K) {α : M} (hα : α ∈ κ) :
    succ α ∈ κ := by
  have := hκ.ord
  have hαo : IsOrdinal α := .of_mem hα
  have := hαo.succ
  rcases IsOrdinal.mem_trichotomy (α := succ α) (β := κ) with h | rfl | h
  · exact h
  · exfalso
    obtain ⟨C, U, ⟨hC, hU⟩, hUK⟩ := hκ.fam
    obtain ⟨V, hV⟩ := separation_exists U (fun x => ∃ β ∈ α, x ∈ C ‘ β)
      (by clear * -; definability)
    have hsub : ∀ β ∈ α, β ∈ succ α := fun β hβ => mem_succ_iff.2 (.inr hβ)
    have hVK : V ∈ K := hκ.small α hα C V ⟨fun β hβ => hC β (hsub β hβ), fun x => by
      rw [hV, and_iff_right_iff_imp]
      rintro ⟨β, hβ, hx⟩; exact (hU x).2 ⟨β, hsub β hβ, hx⟩⟩
    have hCK := (hC α (mem_succ_self α)).2
    refine hUK (hK.closed.mem_of_unique (P := fun U => ∀ x, x ∈ U ↔ x ∈ V ∨ x ∈ C ‘ α) ?_
      (fun x => ?_) fun U' h' => ?_)
    · generalize C ‘ α = W at hCK
      clear * - hVK hCK; kdefinability
    all_goals
      have key : ∀ x, x ∈ U ↔ x ∈ V ∨ x ∈ C ‘ α := fun x => by
        rw [hU, hV, hU]
        constructor
        · rintro ⟨β, hβ, hx⟩
          rcases mem_succ_iff.1 hβ with rfl | hβ'
          exacts [.inr hx, .inl ⟨⟨β, hβ, hx⟩, β, hβ', hx⟩]
        · rintro (⟨h, -⟩ | h); exacts [h, ⟨α, mem_succ_self α, h⟩]
    · exact key x
    · ext x; rw [h', key]
  · rcases mem_succ_iff.1 h with rfl | h
    exacts [absurd hα (mem_irrefl _), absurd h (mem_asymm hα)]

/-! ### Levels of a norm -/

lemma lev_mono {φ α β : M} (hβ : IsOrdinal β) (h : α ∈ succ β) : lev φ α ⊆ lev φ β := fun x hx => by
  obtain ⟨h₁, h₂⟩ := mem_lev_iff.1 hx
  refine mem_lev_iff.2 ⟨h₁, ?_⟩
  rcases mem_succ_iff.1 h₂ with h₂ | h₂
  exacts [h₂ ▸ h, hβ.succ.transitive _ h _ h₂]

/-- The restriction of `φ` to `lev φ α` has the same levels up to `α`. -/
lemma lev_restrict {φ α β : M} (hφ : IsFunction φ) (hα : IsOrdinal α) (hβ : β ∈ succ α) :
    lev (φ ↾ (lev φ α)) β = lev φ β := by
  have hsub : lev φ α ⊆ domain φ := fun z hz => (mem_lev_iff.1 hz).1
  have hdom : domain (φ ↾ (lev φ α)) = lev φ α := by
    rw [domain_restrict_eq]; exact inter_eq_right_of_subset hsub
  have hv : ∀ z ∈ lev φ α, (φ ↾ (lev φ α)) ‘ z = φ ‘ z := fun z hz =>
    value_restrict' hφ.mem_function hsub hz
  ext z
  rw [mem_lev_iff, hdom]
  constructor
  · rintro ⟨h₁, h₂⟩; rw [hv z h₁] at h₂; exact mem_lev_iff.2 ⟨hsub z h₁, h₂⟩
  · intro h₁
    have h₄ := lev_mono hα hβ z h₁
    exact ⟨h₄, by rw [hv z h₄]; exact (mem_lev_iff.1 h₁).2⟩

/-- Representations can be pulled back along reductions. -/
lemma KRep.of_wle {κ ψ X X' : M} (hK : IsCutClass K) (hψ : KRep K κ ψ X) (h : WLE X' X) :
    ∃ φ, KRep K κ φ X' := by
  obtain ⟨g, hg, hgc, hX'⟩ := wadgeLE_iff.1 h
  obtain ⟨φ, hφ, hφr⟩ := exists_graph (X := X') (Y := κ) (fun x => ψ ‘ (g ‘ x))
    (by clear * -; definability) fun x hx => value_mem hψ.fn ((hX' x).1 hx).2
  have hv : ∀ x ∈ X', φ ‘ x = ψ ‘ (g ‘ x) := fun x hx => value_eq hφ ((hφr _ _).2 ⟨hx, rfl⟩)
  refine ⟨φ, hφ, h.subset, fun α hα => hK.wle_mem (wadgeLE_iff.2 ⟨g, hg, hgc, fun x => ?_⟩)
    (hψ.mem α hα)⟩
  rw [mem_lev_iff, domain_eq_of_mem_function hφ, hψ.mem_lev]
  constructor
  · rintro ⟨hx, h⟩; rw [hv x hx] at h; exact ⟨((hX' x).1 hx).1, ((hX' x).1 hx).2, h⟩
  · rintro ⟨hx, h₁, h₂⟩
    have hx' := (hX' x).2 ⟨hx, h₁⟩; exact ⟨hx', by rwa [hv x hx']⟩

/-! ### Representations from definable relations -/

/-- **The union over `κ` of sets in `K`, given by a relation `R α x`, has a representation `φ`.**
Moreover `φ(x) ≤ α` whenever `R α x`. -/
theorem IsAdd.exists_rep_rel {κ U : M} (hκ : IsAdd K κ) (hK : IsCutClass K) (R : M → M → Prop)
    (hR : ℒₛₑₜ-relation R)
    (hRK : ∀ α ∈ κ, ∀ S, (∀ x, x ∈ S ↔ x ∈ (ω : M) ^ (ω : M) ∧ R α x) → S ∈ K)
    (hU : ∀ x, x ∈ U ↔ x ∈ (ω : M) ^ (ω : M) ∧ ∃ α ∈ κ, R α x) :
    ∃ φ, KRep K κ φ U ∧ ∀ α ∈ κ, ∀ x ∈ (ω : M) ^ (ω : M), R α x → x ∈ lev φ α := by
  have hκo := hκ.ord
  -- `φ(x)` is the least `α` with `R α x`
  obtain ⟨φ, hφ⟩ := separation_exists (U ×ˢ κ) (fun p => R (kpair.π₂ p) (kpair.π₁ p) ∧
    ∀ β ∈ kpair.π₂ p, ¬ R β (kpair.π₁ p)) (by clear * - hR; definability)
  have hφ' : ∀ x α, ⟨x, α⟩ₖ ∈ φ ↔ (x ∈ U ∧ α ∈ κ) ∧ R α x ∧ ∀ β ∈ α, ¬ R β x := fun x α => by
    rw [hφ, kpair_mem_iff]; simp
  have hle : ∀ x α β, ⟨x, β⟩ₖ ∈ φ → α ∈ κ → R α x → β ∈ succ α := fun x α β h hα hRα => by
    obtain ⟨⟨-, hβ⟩, -, h₂⟩ := (hφ' _ _).1 h
    have : IsOrdinal α := .of_mem hα
    have : IsOrdinal β := .of_mem hβ
    rcases IsOrdinal.mem_trichotomy (α := α) (β := β) with h' | h' | h'
    exacts [absurd hRα (h₂ α h'), mem_succ_iff.2 (.inl h'.symm), mem_succ_iff.2 (.inr h')]
  have hf : φ ∈ κ ^ U := mem_function.intro (fun p hp => ((hφ p).1 hp).1) fun x hx => by
    obtain ⟨-, α, hα, hxα⟩ := (hU x).1 hx
    obtain ⟨β, ⟨hβo, ⟨hβ, hxβ⟩, hmin⟩, -⟩ := exists_least_ordinal (fun α => α ∈ κ ∧ R α x)
      (by clear * - hR; definability) ⟨α, .of_mem hα, hα, hxα⟩
    have hβm : ∀ γ ∈ β, ¬ R γ x := fun γ hγ h' => hmin γ hγ ⟨hκo.transitive _ hβ _ hγ, h'⟩
    refine ⟨β, (hφ' _ _).2 ⟨⟨hx, hβ⟩, hxβ, hβm⟩, fun γ hγ => ?_⟩
    obtain ⟨⟨-, hγκ⟩, h₁, h₂⟩ := (hφ' _ _).1 hγ
    have : IsOrdinal γ := .of_mem hγκ
    rcases IsOrdinal.mem_trichotomy (α := γ) (β := β) with h' | h' | h'
    exacts [absurd h₁ (hβm γ h'), h', absurd hxβ (h₂ β h')]
  have hdom := domain_eq_of_mem_function hf
  have hlast : ∀ α ∈ κ, ∀ x ∈ (ω : M) ^ (ω : M), R α x → x ∈ lev φ α := fun α hα x hx h => by
    have hxU := (hU x).2 ⟨hx, α, hα, h⟩
    exact mem_lev_iff.2 ⟨hdom ▸ hxU, hle x α _ (kpair_value_mem hf hxU) hα h⟩
  refine ⟨φ, ⟨hf, fun x hx => ((hU x).1 hx).1, fun α hα => ?_⟩, hlast⟩
  -- the level `α` is a union over `succ α`
  have hsα := hκ.succ_mem hK hα
  obtain ⟨T, hT⟩ := separation_exists (κ ×ˢ ((ω : M) ^ (ω : M)))
    (fun p => R (kpair.π₁ p) (kpair.π₂ p)) (by clear * - hR; definability)
  obtain ⟨C, hC⟩ := exists_graph' (succ α) (sec T) (by clear * -; definability)
  have hC' : ∀ β ∈ succ α, ∀ x, x ∈ C ‘ β ↔ x ∈ (ω : M) ^ (ω : M) ∧ R β x := fun β hβ x => by
    have hβκ := hκo.transitive _ hsα _ hβ
    rw [hC β hβ, mem_sec_iff, hT, kpair_mem_iff]
    simp only [kpair.π₁_kpair, kpair.π₂_kpair]; tauto
  refine hκ.small _ hsα C _ ⟨fun β hβ => ⟨fun x hx => ((hC' β hβ x).1 hx).1,
    hRK β (hκo.transitive _ hsα _ hβ) _ (hC' β hβ)⟩, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · obtain ⟨hxU, h'⟩ := mem_lev_iff.1 hx
    rw [hdom] at hxU
    exact ⟨_, h', (hC' _ h' x).2 ⟨((hU x).1 hxU).1,
      ((hφ' _ _).1 (kpair_value_mem hf hxU)).2.1⟩⟩
  · rintro ⟨β, hβ, hx⟩
    obtain ⟨hx, h⟩ := (hC' β hβ x).1 hx
    exact lev_mono (.of_mem hα) hβ x (hlast β (hκo.transitive _ hsα _ hβ) x hx h)

/-! ### Representations of all sets reducible to `A` -/

section Representations
variable {q j c F ρ lam κ φ U : M} (hK : IsCutClass (RealOD q)) (hF : F ∈ OD q)
  (hφ : KRep (RealOD q) κ φ U) (hUK : U ∉ RealOD q) (hon : ∀ α ∈ κ, ∃ x ∈ U, φ ‘ x = α)
  (hκ : IsAdd (RealOD q) κ)

include hK hF hφ hUK hon hκ in
/-- For `β < κ` the traces of all sets `lev φ γ`, `γ ≤ β`, are in `OD⟨q,x⟩` on a cone. -/
lemma onCone_trace_lev {β : M} (hβ : β ∈ κ) :
    OnCone F fun x => ∀ γ ∈ succ β, trace F (lev φ γ) x ∈ OD ⟨q, x⟩ₖ := by
  obtain ⟨r, hr, h⟩ := onCone_mem_OD hF (hφ.restrict_mem hκ hK hUK hon hβ)
  have := hκ.ord
  have hβo : IsOrdinal β := .of_mem hβ
  refine ⟨r, hr, fun x hx hrx γ hγ => ?_⟩
  have hψ := h x hx hrx
  have hOD := OD.isDefClosed (⟨q, x⟩ₖ : M)
  obtain ⟨hq, hxK⟩ := of_kpair_OD (self_mem_OD (⟨q, x⟩ₖ : M))
  have hγK := ordinal_mem_OD (⟨q, x⟩ₖ : M) (.of_mem (h := hβo.succ) hγ)
  rw [← lev_restrict (IsFunction.of_mem hφ.fn) hβo hγ]
  exact hOD.fun_mem (f := fun v => trace (v 0) (lev (v 1) (v 2)) (v 3))
    (v := ![F, φ ↾ (lev φ β), γ, x]) (by kdefinability)
    (by simp [Fin.forall_fin_succ, OD.subset_of_mem hq hF, hψ, hγK, hxK])

include hK hF hφ hUK hon hκ in
/-- The set of `x` at which the traces of all sets `lev φ γ`, `γ < β`, are in `OD⟨q,x⟩`, and a point
of `lev φ β`. -/
lemma lowTrace_mem {β r S : M} (hj : j ∈ OD q) (hr : r ∈ (ω : M) ^ (ω : M)) (hβ : β ∈ κ)
    (hS : ∀ w, w ∈ S ↔ w ∈ (ω : M) ^ (ω : M) ∧ RLe F r (nth j w 0) ∧
      (∀ γ ∈ β, trace F (lev φ γ) (nth j w 0) ∈ OD ⟨q, nth j w 0⟩ₖ) ∧ nth j w 1 ∈ lev φ β) :
    S ∈ RealOD q := by
  have hκo := hκ.ord
  have hβo : IsOrdinal β := .of_mem hβ
  have hψ := hφ.restrict_mem hκ hK hUK hon hβ
  have hlv : ∀ γ ∈ succ β, lev (φ ↾ (lev φ β)) γ = lev φ γ := fun γ hγ =>
    lev_restrict (IsFunction.of_mem hφ.fn) hβo hγ
  generalize φ ↾ (lev φ β) = ψ at hψ hlv
  have hjK := OD_subset_RealOD q hj
  have hFK := OD_subset_RealOD q hF
  have hqK := OD_subset_RealOD q (self_mem_OD q)
  have hrK := hK.real r hr
  have hβK := hK.ord β hβo
  have key : ∀ w, w ∈ S ↔ w ∈ (ω : M) ^ (ω : M) ∧ RLe F r (nth j w 0) ∧
      (∀ γ ∈ β, trace F (lev ψ γ) (nth j w 0) ∈ OD ⟨q, nth j w 0⟩ₖ) ∧ nth j w 1 ∈ lev ψ β :=
    fun w => by
      rw [hS, hlv β (mem_succ_self β)]
      refine and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ =>
        forall₂_congr fun γ hγ => ?_
      rw [hlv γ (mem_succ_iff.2 (.inr hγ))]
  exact hK.closed.mem_of_unique (P := fun S => ∀ w, w ∈ S ↔ w ∈ (ω : M) ^ (ω : M) ∧
    RLe F r (nth j w 0) ∧ (∀ γ ∈ β, trace F (lev ψ γ) (nth j w 0) ∈ OD ⟨q, nth j w 0⟩ₖ) ∧
      nth j w 1 ∈ lev ψ β) (by clear * - hψ hjK hFK hqK hrK hβK; kdefinability) key
        fun S' h' => by ext w; rw [h', key]

include hK hF hφ in
/-- The set of codes of `x`, `z` such that `x` is not in the cone, or the trace of `lev φ β` is not
in `OD⟨q,x⟩` and `z` is not in `lev φ β`. -/
lemma highTrace_mem {β r S : M} (hj : j ∈ OD q) (hr : r ∈ (ω : M) ^ (ω : M)) (hβ : β ∈ κ)
    (hS : ∀ w, w ∈ S ↔ w ∈ (ω : M) ^ (ω : M) ∧ (¬ RLe F r (nth j w 0) ∨
      (trace F (lev φ β) (nth j w 0) ∉ OD ⟨q, nth j w 0⟩ₖ ∧ nth j w 1 ∉ lev φ β))) :
    S ∈ RealOD q := by
  have hL := hφ.mem β hβ
  generalize lev φ β = L at hL hS
  have hjK := OD_subset_RealOD q hj
  have hFK := OD_subset_RealOD q hF
  have hqK := OD_subset_RealOD q (self_mem_OD q)
  have hrK := hK.real r hr
  exact hK.closed.mem_of_unique (P := fun S => ∀ w, w ∈ S ↔ w ∈ (ω : M) ^ (ω : M) ∧
    (¬ RLe F r (nth j w 0) ∨ (trace F L (nth j w 0) ∉ OD ⟨q, nth j w 0⟩ₖ ∧ nth j w 1 ∉ L)))
    (by clear * - hL hjK hFK hqK hrK; kdefinability) hS fun S' h' => by ext w; rw [h', hS]

variable (h : IsCut (RealOD q) ρ lam) (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M)
  (hcf : UncountableCof lam) (hd : IsDegSys j c F) (hj : j ∈ OD q) (hc : c ∈ OD q)

include hK hF hφ hUK hκ h hM hAD hDC hcf hd hc in
/-- On a cone the trace of some `lev φ β` is not in `OD⟨q,x⟩`. -/
lemma onCone_exists_trace :
    OnCone F fun x => ∃ β ∈ κ, trace F (lev φ β) x ∉ OD ⟨q, x⟩ₖ := by
  have hκc := hκ.uncountableCof hφ h hK hM hAD hDC hcf hUK
  have h0 : (0 : M) ∈ κ := by
    have : ∃ x, x ∈ U := by
      by_contra! hcon
      have : U = ∅ := by ext z; simp [hcon z]
      exact hUK (this ▸ hK.ord _ .empty)
    obtain ⟨x, hx⟩ := this
    have := hκ.ord
    exact IsOrdinal.empty_mem_iff_nonempty.2 ⟨_, value_mem hφ.fn hx⟩
  refine (hd.trace_not_mem hM hAD hDC hF hc hφ.sub hUK).mono fun x hx hxU => ?_
  have hval : ∀ y, φ ‘ y ∈ κ := fun y => by
    by_cases hy : y ∈ U
    · exact value_mem hφ.fn hy
    · have : φ ‘ y = 0 := by
        rw [zero_def]; ext z
        simp only [value, mem_sep_iff, not_mem_empty, iff_false]
        rintro ⟨-, w, -, hw⟩; exact hy (mem_of_mem_functions hφ.fn hw).1
      rw [this]; exact h0
  obtain ⟨f, hf⟩ := exists_graph' (ω : M) (fun e => φ ‘ (rev F e x)) (by clear * -; definability)
  obtain ⟨β, hβ, hb⟩ := hκc f fun e he => by rw [hf e he]; exact hval _
  refine ⟨β, hβ, ?_⟩
  have : trace F (lev φ β) x = trace F U x := by
    ext e
    rw [mem_trace_iff, mem_trace_iff, hφ.mem_lev]
    refine and_congr_right fun he => and_iff_left ?_
    have := hb e he
    rw [hf e he] at this; exact mem_succ_iff.2 (.inr this)
  rwa [this]

include hK hF hφ hUK hon hκ h hM hAD hDC hcf hd hj hc in
/-- A set outside `K` such that it and its complement have representations. -/
theorem exists_rep_both : ∃ X ⊆ (ω : M) ^ (ω : M), X ∉ RealOD q ∧
    (∃ χ, KRep (RealOD q) κ χ X) ∧ ∃ χ, KRep (RealOD q) κ χ (((ω : M) ^ (ω : M)) \ X) := by
  have hκo := hκ.ord
  obtain ⟨r, hr, hrx⟩ := onCone_exists_trace hK hF hφ hUK hκ h hM hAD hDC hcf hd hc
  -- `x` is above `r`, `z ∈ U`, and the traces of `lev φ γ` are in `OD⟨q,x⟩` for `γ < φ(z)`
  obtain ⟨X, hX⟩ := separation_exists ((ω : M) ^ (ω : M)) (fun w => RLe F r (nth j w 0) ∧
    nth j w 1 ∈ U ∧ ∀ γ ∈ φ ‘ (nth j w 1), trace F (lev φ γ) (nth j w 0) ∈ OD ⟨q, nth j w 0⟩ₖ)
    (by clear * -; definability)
  have hφo : ∀ z ∈ U, IsOrdinal (φ ‘ z) := fun z hz => .of_mem (value_mem hφ.fn hz)
  refine ⟨X, fun w hw => ((hX w).1 hw).1, fun hXK => hUK ?_, ?_, ?_⟩
  · -- `U` is a projection of `X`
    have key : ∀ z, z ∈ U ↔ ∃ w ∈ X, z = nth j w 1 := fun z => by
      constructor
      · intro hz
        have hzR := hφ.sub z hz
        obtain ⟨x, hx, hx₁, hx₂⟩ := IsDegSys.exists_of_cofinal
          (hd.cofinal_of_onCone ⟨r, hr, fun x _ h => h⟩)
          (onCone_trace_lev hK hF hφ hUK hon hκ (value_mem hφ.fn hz))
        refine ⟨rpair j x z, (hX _).2 ⟨rpair_mem hd.coding hx hzR, ?_⟩, ?_⟩
        · rw [nth_rpair₀ hd.coding hx hzR, nth_rpair₁ hd.coding hx hzR]
          exact ⟨hx₁, hz, fun γ hγ => hx₂ γ (mem_succ_iff.2 (.inr hγ))⟩
        · rw [nth_rpair₁ hd.coding hx hzR]
      · rintro ⟨w, hw, rfl⟩; exact ((hX w).1 hw).2.2.1
    have hjK := OD_subset_RealOD q hj
    exact hK.closed.mem_of_unique (P := fun U => ∀ z, z ∈ U ↔ ∃ w ∈ X, z = nth j w 1)
      (by clear * - hXK hjK; kdefinability) key fun U' h' => by ext z; rw [h', key]
  · obtain ⟨χ, hχ, -⟩ := hκ.exists_rep_rel hK (U := X) (fun β w => RLe F r (nth j w 0) ∧
      (∀ γ ∈ β, trace F (lev φ γ) (nth j w 0) ∈ OD ⟨q, nth j w 0⟩ₖ) ∧ nth j w 1 ∈ lev φ β)
      (by clear * -; definability)
      (fun β hβ S hS => lowTrace_mem hK hF hφ hUK hon hκ hj hr hβ hS) fun w => by
        rw [hX]
        refine and_congr_right fun _ => ⟨fun ⟨h₁, h₂, h₃⟩ => ?_, ?_⟩
        · exact ⟨_, value_mem hφ.fn h₂, h₁, h₃, hφ.mem_lev.2 ⟨h₂, mem_succ_self _⟩⟩
        · rintro ⟨β, hβ, h₁, h₂, h₃⟩
          obtain ⟨h₃, h₄⟩ := hφ.mem_lev.1 h₃
          have hβo : IsOrdinal β := .of_mem hβ
          refine ⟨h₁, h₃, fun γ hγ => h₂ γ ?_⟩
          rcases mem_succ_iff.1 h₄ with h₄ | h₄
          exacts [h₄ ▸ hγ, hβo.transitive _ h₄ _ hγ]
    exact ⟨χ, hχ⟩
  · obtain ⟨χ, hχ, -⟩ := hκ.exists_rep_rel hK (U := ((ω : M) ^ (ω : M)) \ X)
      (fun β w => ¬ RLe F r (nth j w 0) ∨
        (trace F (lev φ β) (nth j w 0) ∉ OD ⟨q, nth j w 0⟩ₖ ∧ nth j w 1 ∉ lev φ β))
      (by clear * -; definability)
      (fun β hβ S hS => highTrace_mem hK hF hφ hj hr hβ hS) fun w => by
        rw [mem_sdiff_iff, hX]
        refine and_congr_right fun hw => ?_
        have hx := nth_mem hd.coding hw (zero_mem_ω (V := M))
        constructor
        · intro hn
          by_cases h₁ : RLe F r (nth j w 0)
          · by_cases h₂ : nth j w 1 ∈ U
            · obtain ⟨β, hβ, h₃⟩ : ∃ β ∈ φ ‘ (nth j w 1),
                  trace F (lev φ β) (nth j w 0) ∉ OD ⟨q, nth j w 0⟩ₖ := by
                by_contra! hcon; exact hn ⟨hw, h₁, h₂, hcon⟩
              have hβκ := hκo.transitive _ (value_mem hφ.fn h₂) _ hβ
              refine ⟨β, hβκ, .inr ⟨h₃, fun h₄ => ?_⟩⟩
              rcases mem_succ_iff.1 (hφ.mem_lev.1 h₄).2 with h₅ | h₅
              exacts [mem_irrefl _ (h₅ ▸ hβ), mem_asymm hβ h₅]
            · obtain ⟨β, hβ, h₃⟩ := hrx _ hx h₁
              exact ⟨β, hβ, .inr ⟨h₃, fun h₄ => h₂ (hφ.mem_lev.1 h₄).1⟩⟩
          · obtain ⟨z, hz⟩ : ∃ z, z ∈ U := by
              by_contra! hcon
              have : U = ∅ := by ext z; simp [hcon z]
              exact hUK (this ▸ hK.ord _ .empty)
            exact ⟨_, value_mem hφ.fn hz, .inl h₁⟩
        · rintro ⟨β, hβ, h₁⟩ ⟨-, h₂, h₃, h₄⟩
          obtain ⟨h₅, h₆⟩ := h₁.resolve_left fun h => h h₂
          have hβo : IsOrdinal β := .of_mem hβ
          have := hφo _ h₃
          rcases IsOrdinal.mem_trichotomy (α := φ ‘ (nth j w 1)) (β := β) with h₇ | h₇ | h₇
          · exact h₆ (hφ.mem_lev.2 ⟨h₃, mem_succ_iff.2 (.inr h₇)⟩)
          · exact h₆ (hφ.mem_lev.2 ⟨h₃, mem_succ_iff.2 (.inl h₇)⟩)
          · exact h₅ (h₄ β h₇)
    exact ⟨χ, hχ⟩

end Representations

/-- Every set reducible to `A` has a representation. For `Γ̌` apply this to the complement.
-/
theorem IsPt.exists_rep {q j c F ρ lam κ A : M} (hA : IsPt (RealOD q) ρ lam A)
    (hK : IsCutClass (RealOD q)) (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M)
    (hcf : UncountableCof lam) (hd : IsDegSys j c F) (hj : j ∈ OD q) (hc : c ∈ OD q)
    (hF : F ∈ OD q) (hκ : IsAdd (RealOD q) κ) {X : M} (hX : WLE X A) :
    ∃ φ, KRep (RealOD q) κ φ X := by
  obtain ⟨C, U, hC, hUK⟩ := hκ.fam
  obtain ⟨φ₀, hφ₀⟩ := hκ.exists_rep hC fun α hα => hκ.succ_mem hK hα
  obtain ⟨φ, hφ, hon, -⟩ := hφ₀.exists_onto hκ hUK
  obtain ⟨Y, hY, hYK, ⟨χ, hχ⟩, χ', hχ'⟩ :=
    exists_rep_both hK hF hφ hUK hon hκ hA.cut hM hAD hDC hcf hd hj hc
  rcases hA.wle_of_not_mem hM hAD hDC hY hYK with h | h
  · exact hχ.of_wle hK (hX.trans h)
  · refine hχ'.of_wle hK (hX.trans ?_)
    have := h.compl
    rwa [sdiff_sdiff_reals hA.sub] at this

end ADPlus
