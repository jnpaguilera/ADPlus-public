import ADPlus.PointclassNorm
import ADPlus.DegreeSystemExists

/-!
# The cut has cofinality `ω`

* `IsPt.cone_Lx`, `IsPt.not_mem_iff`, `IsPt.trace_mem`: if no function on `ω` is
  cofinal in the cut, the trace of `A` at `x` is in `OD⟨q,x⟩` on a cone. This contradicts the trace
  lemma.
* `IsCut.exists_cofinal`, `ADReal.exists_cut_cofinal_conditional`: Lemma `cf` of the manuscript. The
  second form has the hypothesis that every set of reals is `∞`-Borel, which `ADReal.isInfBorel`
  proves.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {K : Set M}

/-! ### The relations `L^α_x` -/

lemma mem_Lx_iff {F φ α x a b : M} : ⟨a, b⟩ₖ ∈ Lx F φ α x ↔ (a ∈ (ω : M) ∧ b ∈ (ω : M)) ∧
    rev F a x ∈ lev φ α ∧ rev F b x ∈ lev φ α ∧ φ ‘ (rev F a x) ⊆ φ ‘ (rev F b x) := by
  simp only [Lx, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]

lemma Lx_definable (F φ : M) : ℒₛₑₜ-function₂ (Lx F φ) := by
  have : ℒₛₑₜ-relation₃ (fun y α x : M => ∀ p, p ∈ y ↔ p ∈ (ω : M) ×ˢ (ω : M) ∧
    rev F (kpair.π₁ p) x ∈ lev φ α ∧ rev F (kpair.π₂ p) x ∈ lev φ α ∧
      φ ‘ (rev F (kpair.π₁ p) x) ⊆ φ ‘ (rev F (kpair.π₂ p) x)) := by definability
  refine this.of_iff fun v => ?_
  simp only [mem_ext_iff (x := v 0), Lx, mem_sep_iff]
  exact Iff.rfl

instance IsQ.kdefinable {K : Set M} : KDef₁ K (IsQ : M → Prop) := by unfold IsQ; kdefinability
instance IsQ.definable : ℒₛₑₜ-predicate[M] IsQ := KDef.definable (K := (∅ : Set M)) inferInstance

/-- The relations `L^α_x` satisfy the condition `IsQ`. -/
lemma isQ_Lx {F φ α x : M} (hα : IsOrdinal α) : IsQ (Lx F φ α x) := by
  refine ⟨fun p hp => by simp only [Lx, mem_sep_iff] at hp; exact hp.1, fun S hS hne => ?_⟩
  have hS' : ∀ a ∈ S, a ∈ (ω : M) ∧ rev F a x ∈ lev φ α := fun a ha => by
    obtain ⟨h₁, h₂, -⟩ := mem_Lx_iff.1 (hS a ha); exact ⟨h₁.1, h₂⟩
  have ho : ∀ a ∈ S, IsOrdinal (φ ‘ (rev F a x)) := fun a ha =>
    .of_mem (h := hα.succ) (mem_lev_iff.1 (hS' a ha).2).2
  obtain ⟨b, hb, hmin⟩ := exists_least_value (S := S) (fun a => φ ‘ (rev F a x))
    (by clear * -; definability) ho hne
  exact ⟨b, hb, fun a ha => mem_Lx_iff.2 ⟨⟨(hS' b hb).1, (hS' a ha).1⟩, (hS' b hb).2, (hS' a ha).2,
    (ord_subset_iff (ho b hb) (ho a ha)).2 (hmin a ha)⟩⟩

/-! ### Relations on `ω` coded by reals -/

/-- The relation on `ω` coded by the real `y`, by means of an enumeration `e` of `modSet`. -/
noncomputable def relOf (e y : M) : M :=
  {p ∈ (ω : M) ×ˢ (ω : M) ; ⟨∅, p⟩ₖ ∈ subsetOf e modSet y}
lemma mem_relOf_iff {e y p : M} : p ∈ relOf e y ↔ p ∈ (ω : M) ×ˢ (ω : M) ∧
    ⟨∅, p⟩ₖ ∈ subsetOf e modSet y := by simp only [relOf, mem_sep_iff]
instance relOf_kdefinable {K : Set M} : KFun₂ K (relOf : M → M → M) := by
  refine KFun.of_mem ?_
  have : KDef₃ K fun p e y : M => p ∈ (ω : M) ×ˢ (ω : M) ∧ ⟨∅, p⟩ₖ ∈ subsetOf e modSet y := by
    kdefinability
  exact this.of_iff fun v => mem_relOf_iff
instance relOf_definable : ℒₛₑₜ-function₂[M] relOf := KDef.definable (K := (∅ : Set M))
    inferInstance

lemma exists_relOf {e Q : M} (he : IsEnum e (modSet : M)) (hQ : Q ⊆ (ω : M) ×ˢ (ω : M)) :
    ∃ y ∈ (ω : M) ^ (ω : M), relOf e y = Q := by
  obtain ⟨S, hS⟩ := separation_exists (modSet : M) (fun p => ∃ x ∈ Q, p = ⟨∅, x⟩ₖ)
    (by clear * -; definability)
  obtain ⟨y, hy, hyS⟩ := exists_subsetOf he (S := S) fun p hp => ((hS p).1 hp).1
  refine ⟨y, hy, ?_⟩
  ext p
  rw [mem_relOf_iff, ← hyS, hS]
  constructor
  · rintro ⟨-, -, x, hx, h⟩; exact (kpair_iff.1 h).2 ▸ hx
  · intro hp
    refine ⟨hQ p hp, ?_, p, hp, rfl⟩
    simp only [modSet, kpair_mem_iff]; exact ⟨empty_mem_finSeq _, hQ p hp⟩

/-! ### Countable unions given by a relation -/

/-- `IsPt.iUnion_wle` for a definable relation. -/
lemma IsPt.iUnion_wle_rel {ρ lam A U : M} (h : IsPt K ρ lam A) (hK : IsCutClass K) (hM : M ⊨ ZF)
    (hAD : AD M) (hDC : DCReal M) (hcf : UncountableCof lam)
    (hun : ∀ X Y, WLE X A → WLE Y A → WLE (X ∪ Y) A) (R : M → M → Prop) (hR : ℒₛₑₜ-relation R)
    (hRA : ∀ n ∈ (ω : M), ∀ S, (∀ v, v ∈ S ↔ v ∈ (ω : M) ^ (ω : M) ∧ R n v) → WLE S A)
    (hU : ∀ v, v ∈ U ↔ v ∈ (ω : M) ^ (ω : M) ∧ ∃ n ∈ (ω : M), R n v) : WLE U A := by
  obtain ⟨T, hT⟩ := separation_exists ((ω : M) ×ˢ ((ω : M) ^ (ω : M)))
    (fun p => R (kpair.π₁ p) (kpair.π₂ p)) (by clear * - hR; definability)
  have hsec : ∀ n ∈ (ω : M), ∀ v, v ∈ sec T n ↔ v ∈ (ω : M) ^ (ω : M) ∧ R n v := fun n hn v => by
    rw [mem_sec_iff, hT, kpair_mem_iff]; simp only [kpair.π₁_kpair, kpair.π₂_kpair]; tauto
  refine h.iUnion_wle hK hM hAD hDC hcf hun (sec T) (by clear * -; definability)
    (fun n hn => hRA n hn _ (hsec n hn)) fun v => ?_
  rw [hU]
  constructor
  · rintro ⟨hv, n, hn, h⟩; exact ⟨n, hn, (hsec n hn v).2 ⟨hv, h⟩⟩
  · rintro ⟨n, hn, h⟩
    obtain ⟨hv, h⟩ := (hsec n hn v).1 h; exact ⟨hv, n, hn, h⟩

section G
variable {q j c F ρ lam κ A φ : M} (hA : IsPt (RealOD q) ρ lam A) (hK : IsCutClass (RealOD q))
  (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) (hcf : UncountableCof lam) (hd : IsDegSys j c F)
  (hj : j ∈ OD q) (hc : c ∈ OD q) (hF : F ∈ OD q) (hκ : IsAdd (RealOD q) κ)
  (hsep : SepProp (RealOD q) (((ω : M) ^ (ω : M)) \ A)) (hφ : KRep (RealOD q) κ φ A)
  (hφb : IsBdd κ φ A) (hφo : ∀ α ∈ κ, ∃ x ∈ A, φ ‘ x = α)

/-! ### The relations `L^α_x` are definable from `x` on a cone -/

include hA hK hM hAD hDC hd hF hκ hφ hφb hφo in
/-- On a cone, if `F_e(x) ∈ A` has norm `α`, then `L^α_x` is in `OD⟨q,x⟩`. -/
theorem IsPt.cone_Lx : OnCone F fun x => ∀ e ∈ (ω : M), rev F e x ∈ A →
    Lx F φ (φ ‘ (rev F e x)) x ∈ OD ⟨q, x⟩ₖ := by
  have hκo := hκ.ord
  have hLd := Lx_definable F φ
  refine hd.cone_forall hDC (fun e x => rev F e x ∈ A → Lx F φ (φ ‘ (rev F e x)) x ∈ OD ⟨q, x⟩ₖ)
    (by clear * - hLd; definability) fun e he => ?_
  -- otherwise there is a pointed function into the set of counterexamples
  have hn : ¬ Cofinal F (fun x => rev F e x ∈ A ∧ Lx F φ (φ ‘ (rev F e x)) x ∉ OD ⟨q, x⟩ₖ) := by
    intro hcof
    obtain ⟨t, ht, hP⟩ := hd.exists_pointed hM hAD _ (by clear * - hLd; definability) hcof
    have hz : ContFn (LII c t) := (ContFn.const ht).LII hd.seq ContFn.id (by definability)
    obtain ⟨β, hβ, h⟩ := hφb.apply ((hd.cont e he).comp hz (by clear * -; definability))
      (by clear * -; definability) fun u hu => (hP u hu).2.1.1
    obtain ⟨r, hr, h'⟩ := onCone_Lx hF (.of_mem hβ)
      (hφ.restrict_mem hκ hK hA.self_not_mem hφo hβ) (IsFunction.of_mem hφ.fn)
    obtain ⟨hzr, ⟨-, h₁⟩, hrz⟩ := hP r hr
    exact h₁ (h' _ hzr hrz _ (hφ.mem_lev.1 (h r hr)).2)
  exact (IsDegSys.not_cofinal_iff.1 hn).mono fun x _ h h₁ => by
    by_contra h₂; exact h ⟨h₁, h₂⟩

/-! ### Membership in the complement of `A` on a cone -/

include hd in
lemma nRel_iff {i Q e e' x : M} (hi : i ∈ (ω : M)) (he : e ∈ (ω : M)) (he' : e' ∈ (ω : M))
    (hx : x ∈ (ω : M) ^ (ω : M)) : NRel j F φ A i Q e e' x ↔
      (rev F e x ∈ A ∧ (rev F i x ∉ A ∨ φ ‘ (rev F e x) ⊆ φ ‘ (rev F i x))) ∧
      ((⟨e', e⟩ₖ ∈ Q ∧ rev F e x ∈ A ∧ (rev F e' x ∉ A ∨ φ ‘ (rev F e x) ∈ φ ‘ (rev F e' x))) ∨
        (⟨e', e⟩ₖ ∉ Q ∧ rev F e' x ∈ A ∧ (rev F e x ∉ A ∨ φ ‘ (rev F e' x) ⊆ φ ‘ (rev F e x)))) :=
            by
  have h₁ := hd.rev_mem hi hx
  have h₂ := hd.rev_mem he hx
  have h₃ := hd.rev_mem he' hx
  rw [NRel, rpair_mem_leS hd.coding h₂ h₁, rpair_mem_ltS hd.coding h₂ h₃,
    rpair_mem_leS hd.coding h₃ h₂]

include hd hκ hφ in
/-- If no pair is a witness against `Q`, then the trace of `A` at `x` is definable from `Q`. -/
lemma trace_mem_of_no_witness {i Q x : M} (hi : i ∈ (ω : M)) (hx : x ∈ (ω : M) ^ (ω : M))
    (hiA : rev F i x ∉ A) (hQO : Q ∈ OD (⟨q, x⟩ₖ : M)) (hQ : IsQ Q)
    (hno : ∀ e ∈ (ω : M), ∀ e' ∈ (ω : M), ¬ NRel j F φ A i Q e e' x) :
    trace F A x ∈ OD ⟨q, x⟩ₖ := by
  have hκo := hκ.ord
  have ho : ∀ y ∈ A, IsOrdinal (φ ‘ y) := fun y hy => .of_mem (value_mem hφ.fn hy)
  have hOD := OD.isDefClosed (⟨q, x⟩ₖ : M)
  -- below a member `e` of the trace, `Q` agrees with the norm
  have key : ∀ e ∈ (ω : M), rev F e x ∈ A → ∀ e' ∈ (ω : M), (⟨e', e⟩ₖ ∈ Q ↔
      rev F e' x ∈ A ∧ φ ‘ (rev F e' x) ⊆ φ ‘ (rev F e x)) := fun e he heA e' he' => by
    have h := hno e he e' he'
    rw [nRel_iff hd hi he he' hx] at h
    simp only [heA, hiA, not_false_eq_true, true_or, and_self, true_and, not_true_eq_false,
      false_or, not_or, not_and] at h
    constructor
    · intro hQe
      have h₁ := h.1 hQe
      by_cases h₂ : rev F e' x ∈ A
      · exact ⟨h₂, (ord_subset_iff (ho _ h₂) (ho _ heA)).2 fun h₃ => h₁.2 h₃⟩
      · exact absurd h₂ h₁.1
    · rintro ⟨h₁, h₂⟩; by_contra hQe; exact h.2 hQe h₁ h₂
  have hdiag : ∀ e ∈ (ω : M), rev F e x ∈ A → ⟨e, e⟩ₖ ∈ Q := fun e he heA =>
    (key e he heA e he).2 ⟨heA, subset_refl _⟩
  -- the part of the field of `Q` outside the trace
  obtain ⟨S, hS⟩ := separation_exists (ω : M) (fun e => ⟨e, e⟩ₖ ∈ Q ∧ rev F e x ∉ A)
    (by clear * -; definability)
  by_cases hne : ∃ e, e ∈ S
  · obtain ⟨b, hb, hbS⟩ := hQ.2 S (fun e he => ((hS e).1 he).2.1) hne
    obtain ⟨hbω, -, hbA⟩ := (hS b).1 hb
    have hbO := ordinal_mem_OD (⟨q, x⟩ₖ : M) (.nat hbω)
    have h₁ : ∀ e, e ∈ trace F A x ↔ e ∈ (ω : M) ∧ ⟨e, e⟩ₖ ∈ Q ∧ ⟨b, e⟩ₖ ∉ Q := fun e => by
      rw [mem_trace_iff]
      refine and_congr_right fun he => ⟨fun heA => ⟨hdiag e he heA, fun h => ?_⟩, fun ⟨h, h'⟩ => ?_⟩
      · exact hbA ((key e he heA b hbω).1 h).1
      · by_contra heA; exact h' (hbS e ((hS e).2 ⟨he, h, heA⟩))
    exact hOD.mem_of_unique (P := fun T => ∀ e, e ∈ T ↔ e ∈ (ω : M) ∧ ⟨e, e⟩ₖ ∈ Q ∧ ⟨b, e⟩ₖ ∉ Q)
      (by clear * - hQO hbO; kdefinability) h₁ fun T' h' => by ext e; rw [h', h₁]
  · push Not at hne
    have h₁ : ∀ e, e ∈ trace F A x ↔ e ∈ (ω : M) ∧ ⟨e, e⟩ₖ ∈ Q := fun e => by
      rw [mem_trace_iff]
      refine and_congr_right fun he => ⟨hdiag e he, fun h => ?_⟩
      by_contra heA; exact hne e ((hS e).2 ⟨he, h, heA⟩)
    exact hOD.mem_of_unique (P := fun T => ∀ e, e ∈ T ↔ e ∈ (ω : M) ∧ ⟨e, e⟩ₖ ∈ Q)
      (by clear * - hQO; kdefinability) h₁ fun T' h' => by ext e; rw [h', h₁]

include hA hK hM hAD hDC hd hc hF hκ hφ hφb hφo in
/-- On a cone, `F_i(x) ∉ A` if and only if every `Q ∈ OD⟨q,x⟩` with `IsQ Q` has a witness.
-/
theorem IsPt.not_mem_iff : OnCone F fun x => ∀ i ∈ (ω : M), (rev F i x ∉ A ↔
    ∀ Q ∈ OD (⟨q, x⟩ₖ : M), IsQ Q → ∃ e ∈ (ω : M), ∃ e' ∈ (ω : M), NRel j F φ A i Q e e' x) := by
  have hκo := hκ.ord
  refine (hd.cone_and (hA.cone_Lx hK hM hAD hDC hd hF hκ hφ hφb hφo)
    (hd.trace_not_mem hM hAD hDC hF hc hA.sub hA.self_not_mem)).mono fun x hx ⟨h₁, h₂⟩ i hi => ?_
  constructor
  · intro hiA Q hQO hQ
    by_contra! hno
    exact h₂ (trace_mem_of_no_witness hd hκ hφ hi hx hiA hQO hQ hno)
  · intro h hiA
    have ho : ∀ y ∈ A, IsOrdinal (φ ‘ y) := fun y hy => .of_mem (value_mem hφ.fn hy)
    obtain ⟨e, he, e', he', hN⟩ := h _ (h₁ i hi hiA) (isQ_Lx (ho _ hiA))
    obtain ⟨⟨heA, hei⟩, h'⟩ := (nRel_iff hd hi he he' hx).1 hN
    have hei := hei.resolve_left fun h => h hiA
    have hsucc : ∀ y ∈ A, φ ‘ y ⊆ φ ‘ (rev F i x) → y ∈ lev φ (φ ‘ (rev F i x)) := fun y hy h => by
      have := ho _ hy; have := ho _ hiA
      exact hφ.mem_lev.2 ⟨hy, mem_succ_iff.2 (IsOrdinal.subset_iff.1 h)⟩
    rcases h' with ⟨hQ, -, h₃⟩ | ⟨hQ, he'A, h₃⟩
    · obtain ⟨-, h₄, -, h₅⟩ := mem_Lx_iff.1 hQ
      have he'A := (hφ.mem_lev.1 h₄).1
      exact mem_irrefl _ (h₅ _ (h₃.resolve_left fun h => h he'A))
    · have h₄ := h₃.resolve_left fun h => h heA
      exact hQ (mem_Lx_iff.2 ⟨⟨he', he⟩, hsucc _ he'A (subset_trans h₄ hei), hsucc _ heA hei, h₄⟩)

/-! ### The trace of `A` on a cone -/

lemma nRel_definable (j F φ A i : M) : ℒₛₑₜ-relation₄ (NRel j F φ A i) := by
  unfold NRel; definability

/-- The set of all `x` such that every `Q ∈ OD⟨q,x⟩` with `IsQ Q` has a witness. -/
lemma exists_witness_set (q j F φ A i : M) : ∃ Z : M, ∀ x, x ∈ Z ↔ x ∈ (ω : M) ^ (ω : M) ∧
    ∀ Q ∈ OD (⟨q, x⟩ₖ : M), IsQ Q → ∃ e ∈ (ω : M), ∃ e' ∈ (ω : M), NRel j F φ A i Q e e' x := by
  have h := nRel_definable j F φ A i
  exact separation_exists _ _ (by definability)

include hA hK hM hAD hDC hcf hd hj hc hF hκ hsep hφ hφb hφo in
/-- For fixed `i`, `e`, `e'` the relation `NRel` is reducible to `A`. -/
lemma IsPt.nRel_wle {i e e' e₀ S : M} (hi : i ∈ (ω : M)) (he : e ∈ (ω : M)) (he' : e' ∈ (ω : M))
    (he₀ : e₀ ∈ RealOD q) (hS : ∀ v, v ∈ S ↔ v ∈ (ω : M) ^ (ω : M) ∧
      NRel j F φ A i (relOf e₀ (nth j v 1)) e e' (nth j v 0)) : WLE S A := by
  have hjK := OD_subset_RealOD q hj
  obtain ⟨hn₀, -, hd₀, -⟩ := nth_cont hd.coding
  have hn := hA.norm hK hM hAD hDC hd hj hκ hsep hφ hφb hφo
  -- the relations `F_a(x) ≤* F_b(x)` and `F_a(x) <* F_b(x)`
  have hrel : ∀ T : M, WLE T A → ∀ a ∈ (ω : M), ∀ b ∈ (ω : M), ∃ X, WLE X A ∧ ∀ v, v ∈ X ↔
      v ∈ (ω : M) ^ (ω : M) ∧ rpair j (rev F a (nth j v 0)) (rev F b (nth j v 0)) ∈ T :=
    fun T hT a ha b hb => by
      obtain ⟨X, hX⟩ := separation_exists ((ω : M) ^ (ω : M))
        (fun v => rpair j (rev F a (nth j v 0)) (rev F b (nth j v 0)) ∈ T)
        (by clear * -; definability)
      exact ⟨X, ((((hd.cont a ha).comp hn₀ hd₀).rpair hd.coding ((hd.cont b hb).comp hn₀ hd₀)).wle
        (by clear * -; definability) hX).trans hT, hX⟩
  obtain ⟨X₁, h₁, hX₁⟩ := hrel _ hn.1 e he i hi
  obtain ⟨X₂, h₂, hX₂⟩ := hrel _ hn.2 e he e' he'
  obtain ⟨X₃, h₃, hX₃⟩ := hrel _ hn.1 e' he' e he
  -- the clopen condition
  obtain ⟨D, hD⟩ := separation_exists ((ω : M) ^ (ω : M))
    (fun v => ⟨e', e⟩ₖ ∈ relOf e₀ (nth j v 1)) (by clear * -; definability)
  have heK := hK.ord e (.nat he)
  have heK' := hK.ord e' (.nat he')
  have hDK : D ∈ RealOD q := hK.closed.mem_of_unique (P := fun D => ∀ v, v ∈ D ↔
    v ∈ (ω : M) ^ (ω : M) ∧ ⟨e', e⟩ₖ ∈ relOf e₀ (nth j v 1))
      (by clear * - heK heK' he₀ hjK; kdefinability) hD fun D' h' => by ext v; rw [h', hD]
  have h₄ := hA.inter_mem hK hM hAD hDC hcf hd hj hc hF h₂ (fun v hv => ((hD v).1 hv).1) hDK
  have h₅ := hA.inter_mem hK hM hAD hDC hcf hd hj hc hF h₃ (sdiff_subset_reals D)
    (hK.compl_mem hDK)
  have h₆ := hA.inter_wle hK hM hAD hDC hsep hd.coding hjK h₁
    (hA.union_wle hK hM hAD hDC hcf hd hj hc hF hκ hsep hφ hφb hφo h₄ h₅)
  convert h₆ using 1
  ext v
  rw [hS, NRel, mem_inter_iff, mem_union_iff, mem_inter_iff, mem_inter_iff, mem_sdiff_iff, hX₁, hX₂,
    hX₃, hD]
  tauto

include hA hK hM hAD hDC hcf hd hj hc hF hκ hsep hφ hφb hφo in
/-- The set of codes of `x`, `y` such that the relation coded by `y` has a witness at `x`. -/
lemma IsPt.exists_wit_wle {i e₀ : M} (hi : i ∈ (ω : M)) (he₀ : e₀ ∈ RealOD q) : ∃ H, WLE H A ∧
    ∀ v, v ∈ H ↔ v ∈ (ω : M) ^ (ω : M) ∧ ∃ e ∈ (ω : M), ∃ e' ∈ (ω : M),
      NRel j F φ A i (relOf e₀ (nth j v 1)) e e' (nth j v 0) := by
  have hun := fun X Y (hX : WLE X A) (hY : WLE Y A) =>
    hA.union_wle hK hM hAD hDC hcf hd hj hc hF hκ hsep hφ hφb hφo hX hY
  have hNd := nRel_definable j F φ A i
  -- the relation for given `e`, `e'`
  let N : M → M → M → Prop := fun e e' v => NRel j F φ A i (relOf e₀ (nth j v 1)) e e' (nth j v 0)
  have hN : ℒₛₑₜ-relation₃ N := by unfold N; clear * - hNd; definability
  have hNA : ∀ e ∈ (ω : M), ∀ e' ∈ (ω : M), ∀ S, (∀ v, v ∈ S ↔ v ∈ (ω : M) ^ (ω : M) ∧ N e e' v) →
      WLE S A := fun e he e' he' S hS =>
    hA.nRel_wle hK hM hAD hDC hcf hd hj hc hF hκ hsep hφ hφb hφo hi he he' he₀ hS
  change ∃ H, WLE H A ∧ ∀ v, v ∈ H ↔ v ∈ (ω : M) ^ (ω : M) ∧ ∃ e ∈ (ω : M), ∃ e' ∈ (ω : M), N e e' v
  clear_value N
  obtain ⟨H, hH⟩ := separation_exists ((ω : M) ^ (ω : M))
    (fun v => ∃ e ∈ (ω : M), ∃ e' ∈ (ω : M), N e e' v) (by clear * - hN; definability)
  refine ⟨H, hA.iUnion_wle_rel hK hM hAD hDC hcf hun (fun e v => ∃ e' ∈ (ω : M), N e e' v)
    (by clear * - hN; definability) (fun e he S hS => ?_) hH, hH⟩
  exact hA.iUnion_wle_rel hK hM hAD hDC hcf hun (fun e' v => N e e' v)
    (by clear * - hN; definability) (hNA e he) hS

include hA hK hM hAD hDC hcf hd hj hc hF hκ hsep hφ hφb hφo in
/-- The right side of `IsPt.not_mem_iff` is reducible to `A`. -/
lemma IsPt.witness_wle {i Z : M} (hi : i ∈ (ω : M)) (hZ : ∀ x, x ∈ Z ↔ x ∈ (ω : M) ^ (ω : M) ∧
    ∀ Q ∈ OD (⟨q, x⟩ₖ : M), IsQ Q → ∃ e ∈ (ω : M), ∃ e' ∈ (ω : M), NRel j F φ A i Q e e' x) :
    WLE Z A := by
  obtain ⟨e₀, he₀, hen⟩ := hK.enum
  have hjK := OD_subset_RealOD q hj
  have hqK := OD_subset_RealOD q (self_mem_OD q)
  obtain ⟨H, hHA, hH⟩ :=
    hA.exists_wit_wle hK hM hAD hDC hcf hd hj hc hF hκ hsep hφ hφb hφo hi he₀
  -- the relations that need no witness
  obtain ⟨B, hB⟩ := separation_exists ((ω : M) ^ (ω : M)) (fun v =>
    ¬ (relOf e₀ (nth j v 1) ∈ OD ⟨q, nth j v 0⟩ₖ ∧ IsQ (relOf e₀ (nth j v 1))))
    (by clear * -; definability)
  have hBK : B ∈ RealOD q := hK.closed.mem_of_unique (P := fun B => ∀ v, v ∈ B ↔
    v ∈ (ω : M) ^ (ω : M) ∧ ¬ (relOf e₀ (nth j v 1) ∈ OD ⟨q, nth j v 0⟩ₖ ∧
      IsQ (relOf e₀ (nth j v 1)))) (by clear * - he₀ hjK hqK; kdefinability) hB
        fun B' h' => by ext v; rw [h', hB]
  refine hA.forall_real hK hM hAD hDC hsep hd.coding hjK
    (hA.union_mem hK hM hAD hDC hcf hd hj hc hF hHA (fun v hv => ((hB v).1 hv).1) hBK) fun x => ?_
  rw [hZ]
  refine and_congr_right fun hx => ?_
  have key : ∀ y ∈ (ω : M) ^ (ω : M), (rpair j x y ∈ H ∪ B ↔ (relOf e₀ y ∈ OD ⟨q, x⟩ₖ →
      IsQ (relOf e₀ y) → ∃ e ∈ (ω : M), ∃ e' ∈ (ω : M), NRel j F φ A i (relOf e₀ y) e e' x)) :=
    fun y hy => by
      rw [mem_union_iff, hH, hB, nth_rpair₀ hd.coding hx hy, nth_rpair₁ hd.coding hx hy,
        and_iff_right (rpair_mem hd.coding hx hy), and_iff_right (rpair_mem hd.coding hx hy)]
      constructor
      · exact fun h h₁ h₂ => h.resolve_right fun h₃ => h₃ ⟨h₁, h₂⟩
      · intro h
        by_contra hn
        rw [not_or, not_not] at hn; exact hn.1 (h hn.2.1 hn.2.2)
  constructor
  · exact fun h y hy => (key y hy).2 fun h₁ h₂ => h _ h₁ h₂
  · intro h Q hQO hQ
    obtain ⟨y, hy, rfl⟩ := exists_relOf hen hQ.1
    exact (key y hy).1 (h y hy) hQO hQ

include hA hK hM hAD hDC hcf hd hj hc hF hκ hsep hφ hφb hφo in
/-- On a cone the trace of `A` at `x` is in `OD⟨q,x⟩`. -/
theorem IsPt.trace_mem : OnCone F fun x => trace F A x ∈ OD ⟨q, x⟩ₖ := by
  obtain ⟨r, hr, hG⟩ := hA.not_mem_iff hK hM hAD hDC hd hc hF hκ hφ hφb hφo
  have hrK := hK.real r hr
  have hFK := OD_subset_RealOD q hF
  -- the cone above `r`
  obtain ⟨Y, hY⟩ := separation_exists ((ω : M) ^ (ω : M)) (fun x => RLe F r x)
    (by clear * -; definability)
  have hYs : Y ⊆ (ω : M) ^ (ω : M) := fun x hx => ((hY x).1 hx).1
  have hYK : Y ∈ RealOD q := hK.closed.mem_of_unique (P := fun Y => ∀ x, x ∈ Y ↔
    x ∈ (ω : M) ^ (ω : M) ∧ RLe F r x) (by clear * - hrK hFK; kdefinability) hY
      fun Y' h' => by ext x; rw [h', hY]
  have hS : ∀ i ∈ (ω : M), ∀ S, (∀ x, x ∈ S ↔ x ∈ (ω : M) ^ (ω : M) ∧
      (RLe F r x ∧ rev F i x ∈ A)) → S ∈ RealOD q := fun i hi S hS => by
    have hSs : S ⊆ (ω : M) ^ (ω : M) := fun x hx => ((hS x).1 hx).1
    obtain ⟨X, hX⟩ := separation_exists ((ω : M) ^ (ω : M)) (fun x => rev F i x ∈ A)
      (by clear * -; definability)
    obtain ⟨Z, hZ⟩ := exists_witness_set q j F φ A i
    have h₁ := hA.inter_mem hK hM hAD hDC hcf hd hj hc hF
      ((hd.cont i hi).wle (by clear * -; definability) hX) hYs hYK
    have h₂ := hA.union_mem hK hM hAD hDC hcf hd hj hc hF
      (hA.witness_wle hK hM hAD hDC hcf hd hj hc hF hκ hsep hφ hφb hφo hi hZ)
      (sdiff_subset_reals Y) (hK.compl_mem hYK)
    have e₁ : S = X ∩ Y := by ext x; rw [hS, mem_inter_iff, hX, hY]; tauto
    have e₂ : ((ω : M) ^ (ω : M)) \ S = Z ∪ (((ω : M) ^ (ω : M)) \ Y) := by
      ext x
      rw [mem_sdiff_iff, mem_union_iff, mem_sdiff_iff, hS, hZ, hY]
      by_cases hx : x ∈ (ω : M) ^ (ω : M)
      · by_cases hrx : RLe F r x
        · simp only [hx, hrx, true_and, not_true_eq_false, or_false]; exact hG x hx hrx i hi
        · simp [hx, hrx]
      · simp [hx]
    refine (hA.mem_iff hM hAD hDC hSs).2 ⟨e₁ ▸ h₁, ?_⟩
    have := (e₂ ▸ h₂ : WLE (((ω : M) ^ (ω : M)) \ S) A).compl
    rwa [sdiff_sdiff_reals hSs] at this
  refine (hd.cone_and ⟨r, hr, fun x _ h => h⟩ (onCone_index_mem hA.cut hK hM hAD hDC hcf hF
    (fun i x => RLe F r x ∧ rev F i x ∈ A) (by clear * -; definability) hS)).mono
      fun x _ ⟨h₁, h₂⟩ => h₂ _ fun i => ?_
  rw [mem_trace_iff, and_iff_right h₁]

/-! ### The contradiction -/

include hA hK hM hAD hDC hcf hd hj hc hF hκ in
/-- The contradiction, for the side whose dual class has the separation property. -/
theorem IsPt.false_of_sep (hsep : SepProp (RealOD q) (((ω : M) ^ (ω : M)) \ A)) : False := by
  obtain ⟨φ, hφ, hφb, hφo⟩ := hA.exists_bdd hK hM hAD hDC hcf hd hj hc hF hκ hsep
  obtain ⟨x, hx, h₁, h₂⟩ := IsDegSys.exists_of_cofinal
    (hd.cofinal_of_onCone (hd.trace_not_mem hM hAD hDC hF hc hA.sub hA.self_not_mem))
    (hA.trace_mem hK hM hAD hDC hcf hd hj hc hF hκ hsep hφ hφb hφo)
  exact h₁ h₂

end G

/-- **Lemma `cf`, first form**: if some set of reals outside `RealOD q` is `∞`-Borel, some function
on `ω` is cofinal in `lam`. (For ordinals, `f ‘ n ∉ β` means `β ≤ f ‘ n`.) -/
theorem IsCut.exists_cofinal {q j c F ρ lam B : M} (h : IsCut (RealOD q) ρ lam)
    (hK : IsCutClass (RealOD q)) (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) (hd : IsDegSys j c F)
    (hj : j ∈ OD q) (hc : c ∈ OD q) (hF : F ∈ OD q) (hB : IsInfBorel ((ω : M) ^ (ω : M)) B)
    (hBq : B ∉ RealOD q) : ∃ f : M, (∀ n ∈ (ω : M), f ‘ n ∈ lam) ∧
      ∀ β ∈ lam, ∃ n ∈ (ω : M), f ‘ n ∉ β := by
  by_contra hcon
  have hcf : UncountableCof lam := fun f hf => by
    by_contra! h'; exact hcon ⟨f, hf, h'⟩
  obtain ⟨κ, hκ⟩ := hK.exists_isAdd hM hB hBq
  obtain ⟨A, hA, hAl, hAn⟩ := h.exists_nonselfdual hK hM hAD hDC hcf
  have hP : IsPt (RealOD q) ρ lam A := ⟨h, hA, hAl, hAn⟩
  have hP' := hP.compl hM hAD hDC
  rcases hP.sep_or hM hAD hDC with hs | hs
  · refine hP'.false_of_sep hK hM hAD hDC hcf hd hj hc hF hκ ?_
    rwa [sdiff_sdiff_reals hA]
  · exact hP.false_of_sep hK hM hAD hDC hcf hd hj hc hF hκ hs

/-- The cut is a limit ordinal. -/
lemma IsCut.succ_mem {ρ lam β : M} (h : IsCut K ρ lam) (hK : IsCutClass K) (hM : M ⊨ ZF)
    (hAD : AD M) (hDC : DCReal M) (hβ : β ∈ lam) : succ β ∈ lam := by
  obtain ⟨π, hπK, hπ⟩ := h.exists_surj_succ hK hM hAD hDC hβ
  have hβo : IsOrdinal β := .of_mem (h := h.ord) hβ
  exact h.lt_of_surj hK hM hAD hβo.succ hπK hπ.2

/-- The usual form of `cf(lam) = ω`: a function from `ω` to `lam` with cofinal range. -/
theorem IsCut.exists_cofinal_function {ρ lam f : M} (h : IsCut K ρ lam) (hK : IsCutClass K)
    (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) (hf : ∀ n ∈ (ω : M), f ‘ n ∈ lam)
    (hc : ∀ β ∈ lam, ∃ n ∈ (ω : M), f ‘ n ∉ β) :
    ∃ g ∈ lam ^ (ω : M), ∀ β ∈ lam, ∃ n ∈ (ω : M), β ∈ g ‘ n := by
  have := h.ord
  obtain ⟨g, hg, hgr⟩ := exists_graph (X := (ω : M)) (Y := lam) (fun n => f ‘ n)
    (by clear * -; definability) hf
  refine ⟨g, hg, fun β hβ => ?_⟩
  obtain ⟨n, hn, hnβ⟩ := hc _ (h.succ_mem hK hM hAD hDC hβ)
  have h₁ : IsOrdinal (f ‘ n) := .of_mem (hf n hn)
  have h₂ : IsOrdinal β := .of_mem hβ
  refine ⟨n, hn, ?_⟩
  rw [value_eq hg ((hgr _ _).2 ⟨hn, rfl⟩)]
  rcases IsOrdinal.mem_trichotomy (α := β) (β := f ‘ n) with h' | h' | h'
  exacts [h', absurd (mem_succ_iff.2 (.inl h'.symm)) hnβ, absurd (mem_succ_iff.2 (.inr h')) hnβ]

/-- **Lemma `cf`**, conditional on Woodin's theorem that all sets of reals are `∞`-Borel: the cut of
a suitable parameter `q` above any given set `A` has a cofinal function on `ω`. -/
theorem ADReal.exists_cut_cofinal_conditional (hBorel : ∀ B ⊆ (ω : M) ^ (ω : M),
    IsInfBorel ((ω : M) ^ (ω : M)) B)
    (hM : M ⊨ ZF) (h : ADReal M) (A : M) : ∃ q ρ lam f : M, A ∈ OD q ∧ IsCutClass (RealOD q) ∧
        IsCut (RealOD q) ρ lam ∧
      (∀ n ∈ (ω : M), f ‘ n ∈ lam) ∧ ∀ β ∈ lam, ∃ n ∈ (ω : M), f ‘ n ∉ β := by
  obtain ⟨j, c, F, hd⟩ := exists_isDegSys (M := M)
  obtain ⟨q, ρ, lam, hq, hK, hcut⟩ := ADReal.exists_cut hM h ⟨A, ⟨j, ⟨c, F⟩ₖ⟩ₖ⟩ₖ
  obtain ⟨hAq, h₁⟩ := of_kpair_OD hq
  obtain ⟨hj, h₂⟩ := of_kpair_OD h₁
  obtain ⟨hc, hF⟩ := of_kpair_OD h₂
  obtain ⟨B, hB, hBq⟩ := exists_reals_not_mem_RealOD hM (h.ad hM) (h.uniformization hM) hK
  obtain ⟨f, hf⟩ := hcut.exists_cofinal hK hM (h.ad hM) (h.dcReal hM) hd hj hc hF
    (hBorel B hB) hBq
  exact ⟨q, ρ, lam, f, hAq, hK, hcut, hf⟩

/-- **Lemma `cf`** with the usual form of cofinality, conditional on Woodin's theorem that all sets
of reals are `∞`-Borel. -/
theorem ADReal.exists_cut_cof_omega_conditional (hBorel : ∀ B ⊆ (ω : M) ^ (ω : M),
    IsInfBorel ((ω : M) ^ (ω : M)) B)
    (hM : M ⊨ ZF) (h : ADReal M) (A : M) : ∃ q ρ lam : M, A ∈ OD q ∧ IsCutClass (RealOD q) ∧
        IsCut (RealOD q) ρ lam ∧
      ∃ g ∈ lam ^ (ω : M), ∀ β ∈ lam, ∃ n ∈ (ω : M), β ∈ g ‘ n := by
  obtain ⟨q, ρ, lam, f, hA, hK, hcut, hf, hc⟩ := ADReal.exists_cut_cofinal_conditional hBorel hM h A
  exact ⟨q, ρ, lam, hA, hK, hcut,
    hcut.exists_cofinal_function hK hM (h.ad hM) (h.dcReal hM) hf hc⟩

end ADPlus
