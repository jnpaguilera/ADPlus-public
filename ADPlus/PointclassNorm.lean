import ADPlus.BoundedRepresentation

/-!
# The norm of `A` and finite unions

Let `φ` be a bounded representation of `A` with values onto `κ`.

* `IsPt.norm`: the relations `x ≤* y` and `x <* y` are reducible to `A`.
* `IsPt.bounded_of_mem`: a subset of `A` that is in `K` is contained in some `lev φ α`.
* `IsPt.union_wle`: the sets reducible to `A` are closed under finite unions.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {K : Set M}

/-! ### The relations of the norm -/

lemma mem_leS_iff {j φ A w : M} : w ∈ leS j φ A ↔ w ∈ (ω : M) ^ (ω : M) ∧ nth j w 0 ∈ A ∧
    (nth j w 1 ∉ A ∨ φ ‘ (nth j w 0) ⊆ φ ‘ (nth j w 1)) := by simp only [leS, mem_sep_iff]
lemma mem_ltS_iff {j φ A w : M} : w ∈ ltS j φ A ↔ w ∈ (ω : M) ^ (ω : M) ∧ nth j w 0 ∈ A ∧
    (nth j w 1 ∉ A ∨ φ ‘ (nth j w 0) ∈ φ ‘ (nth j w 1)) := by simp only [ltS, mem_sep_iff]

instance leS_kdefinable {K : Set M} : KFun₃ K (leS : M → M → M → M) := by
  refine KFun.of_mem ?_
  have : KDef₄ K fun w j φ A : M => w ∈ (ω : M) ^ (ω : M) ∧ nth j w 0 ∈ A ∧
    (nth j w 1 ∉ A ∨ φ ‘ (nth j w 0) ⊆ φ ‘ (nth j w 1)) := by kdefinability
  exact this.of_iff fun v => mem_leS_iff
instance ltS_kdefinable {K : Set M} : KFun₃ K (ltS : M → M → M → M) := by
  refine KFun.of_mem ?_
  have : KDef₄ K fun w j φ A : M => w ∈ (ω : M) ^ (ω : M) ∧ nth j w 0 ∈ A ∧
    (nth j w 1 ∉ A ∨ φ ‘ (nth j w 0) ∈ φ ‘ (nth j w 1)) := by kdefinability
  exact this.of_iff fun v => mem_ltS_iff
instance leS_definable : ℒₛₑₜ-function₃[M] leS := KDef.definable (K := (∅ : Set M)) inferInstance
instance ltS_definable : ℒₛₑₜ-function₃[M] ltS := KDef.definable (K := (∅ : Set M)) inferInstance

lemma rpair_mem_leS {j φ A x y : M} (hj : IsCoding j) (hx : x ∈ (ω : M) ^ (ω : M))
    (hy : y ∈ (ω : M) ^ (ω : M)) :
    rpair j x y ∈ leS j φ A ↔ x ∈ A ∧ (y ∉ A ∨ φ ‘ x ⊆ φ ‘ y) := by
  rw [mem_leS_iff, nth_rpair₀ hj hx hy, nth_rpair₁ hj hx hy, and_iff_right (rpair_mem hj hx hy)]
lemma rpair_mem_ltS {j φ A x y : M} (hj : IsCoding j) (hx : x ∈ (ω : M) ^ (ω : M))
    (hy : y ∈ (ω : M) ^ (ω : M)) :
    rpair j x y ∈ ltS j φ A ↔ x ∈ A ∧ (y ∉ A ∨ φ ‘ x ∈ φ ‘ y) := by
  rw [mem_ltS_iff, nth_rpair₀ hj hx hy, nth_rpair₁ hj hx hy, and_iff_right (rpair_mem hj hx hy)]

lemma ord_subset_iff {a b : M} (ha : IsOrdinal a) (hb : IsOrdinal b) : a ⊆ b ↔ b ∉ a := by
  rcases IsOrdinal.mem_trichotomy (α := a) (β := b) with h | rfl | h
  · exact iff_of_true (hb.transitive _ h) (mem_asymm h)
  · exact iff_of_true (subset_refl _) (mem_irrefl _)
  · exact iff_of_false (fun h' => mem_irrefl _ (h' _ h)) fun h' => h' h

/-- Two ordinals below `κ` have a common bound below `κ`. -/
lemma exists_max {κ α β : M} (hκ : IsOrdinal κ) (hα : α ∈ κ) (hβ : β ∈ κ) :
    ∃ γ ∈ κ, α ∈ succ γ ∧ β ∈ succ γ := by
  have : IsOrdinal α := .of_mem hα
  have : IsOrdinal β := .of_mem hβ
  rcases IsOrdinal.mem_trichotomy (α := α) (β := β) with h | rfl | h
  exacts [⟨β, hβ, mem_succ_iff.2 (.inr h), mem_succ_self _⟩,
      ⟨α, hα, mem_succ_self _, mem_succ_self _⟩,
    ⟨α, hα, mem_succ_self _, mem_succ_iff.2 (.inr h)⟩]

/-! ### Continuous functions belong to `K` -/

/-- A continuous function belongs to every cut class, since it is coded by a real. -/
lemma IsCutClass.cont_mem (hK : IsCutClass K) {L : M}
    (hL : L ∈ ((ω : M) ^ (ω : M)) ^ ((ω : M) ^ (ω : M))) (hc : Cont L) : L ∈ K := by
  obtain ⟨e, heK, he⟩ := hK.enum
  obtain ⟨S, hS⟩ := exists_modulus L
  obtain ⟨x, hx, rfl⟩ := exists_subsetOf he (S := S) fun p hp => ((hS p).1 hp).1
  have hxK := hK.real x hx
  have key : ∀ p, p ∈ L ↔ ∃ w ∈ (ω : M) ^ (ω : M), ∃ y ∈ (ω : M) ^ (ω : M),
      Forces (subsetOf e modSet x) w y ∧ p = ⟨w, y⟩ₖ := fun p => by
    constructor
    · intro hp
      obtain ⟨w, hw, y, hy, rfl⟩ := mem_prod_iff.1 (subset_prod_of_mem_function hL p hp)
      exact ⟨w, hw, y, hy, (forces_modulus_iff hL hc hS hw hy).2 (value_eq hL hp).symm, rfl⟩
    · rintro ⟨w, hw, y, hy, h, rfl⟩
      rw [(forces_modulus_iff hL hc hS hw hy).1 h]; exact kpair_value_mem hL hw
  exact hK.closed.mem_of_unique (P := fun L => ∀ p, p ∈ L ↔ ∃ w ∈ (ω : M) ^ (ω : M),
    ∃ y ∈ (ω : M) ^ (ω : M), Forces (subsetOf e modSet x) w y ∧ p = ⟨w, y⟩ₖ)
      (by clear * - heK hxK; kdefinability) key fun L' h' => by ext p; rw [h', key]

section F
variable {q j c F ρ lam κ A φ : M} (hA : IsPt (RealOD q) ρ lam A) (hK : IsCutClass (RealOD q))
  (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) (hcf : UncountableCof lam) (hd : IsDegSys j c F)
  (hj : j ∈ OD q) (hc : c ∈ OD q) (hF : F ∈ OD q) (hκ : IsAdd (RealOD q) κ)
  (hsep : SepProp (RealOD q) (((ω : M) ^ (ω : M)) \ A)) (hφ : KRep (RealOD q) κ φ A)
  (hφb : IsBdd κ φ A) (hφo : ∀ α ∈ κ, ∃ x ∈ A, φ ‘ x = α)

/-! ### The relations of the norm -/

include hA hK hM hAD hDC hd hj hκ hsep hφ hφb hφo in
/-- The common part of the two cases of `IsPt.norm`. `N β` is an increasing family of sets in `K`;
the set of codes of `x`, `y` with `x ∈ A` and `y` not in `N (φ(x))` is reducible to `A`. -/
lemma IsPt.norm_aux {T : M} (N : M → M → Prop) (hN : ℒₛₑₜ-relation N)
    (hNK : ∀ β ∈ κ, ∀ S, (∀ y, y ∈ S ↔ N β y) → S ∈ RealOD q) (hNA : ∀ β y, N β y → y ∈ A)
    (hNm : ∀ β ∈ κ, ∀ γ ∈ succ β, ∀ y, N γ y → N β y)
    (hT : ∀ w, w ∈ T ↔ w ∈ (ω : M) ^ (ω : M) ∧ nth j w 0 ∈ A ∧ ¬ N (φ ‘ (nth j w 0)) (nth j w 1)) :
    WLE T A := by
  have hjK := OD_subset_RealOD q hj
  obtain ⟨hn₀, hn₁, hd₀, hd₁⟩ := nth_cont hd.coding
  obtain ⟨χ, hχ, hχl⟩ := hκ.exists_rep_rel hK (U := T)
    (fun β w => nth j w 0 ∈ lev φ β ∧ ¬ N β (nth j w 1)) (by clear * - hN; definability)
    (fun β hβ S hS => by
      obtain ⟨B, hB⟩ := separation_exists A (N β) (by clear * - hN; definability)
      have hB' : ∀ y, y ∈ B ↔ N β y := fun y => (hB y).trans (and_iff_right_of_imp (hNA β y))
      have hBK := hNK β hβ B hB'
      have hL := hφ.mem β hβ
      simp only [← hB'] at hS
      generalize lev φ β = L at hL hS
      exact hK.closed.mem_of_unique (P := fun S => ∀ w, w ∈ S ↔ w ∈ (ω : M) ^ (ω : M) ∧
        nth j w 0 ∈ L ∧ nth j w 1 ∉ B) (by clear * - hjK hL hBK; kdefinability) hS
          fun S' h' => by ext w; rw [h', hS]) fun w => by
      rw [hT]
      refine and_congr_right fun _ => ⟨fun ⟨h₁, h₂⟩ => ?_, ?_⟩
      · exact ⟨_, value_mem hφ.fn h₁, hφ.mem_lev.2 ⟨h₁, mem_succ_self _⟩, h₂⟩
      · rintro ⟨β, hβ, h₁, h₂⟩
        obtain ⟨h₁, h₃⟩ := hφ.mem_lev.1 h₁
        exact ⟨h₁, fun h => h₂ (hNm β hβ _ h₃ _ h)⟩
  refine hA.wle_of_bdd hK hM hAD hDC hd hj hκ hsep hφ hφb hφo hχ fun L hL hLc hLT => ?_
  obtain ⟨α, hα, h⟩ := hφb.apply (hn₀.comp (ContFn.of_cont hL hLc) (by clear * -; definability))
    (by clear * -; definability) fun w hw => ((hT _).1 (hLT w hw)).2.1
  refine ⟨α, hα, fun w hw => ?_⟩
  obtain ⟨hR, h₁, h₂⟩ := (hT _).1 (hLT w hw)
  exact lev_mono (.of_mem (h := hκ.ord) hα) (hφ.mem_lev.1 (h w hw)).2 _
    (hχl _ (value_mem hφ.fn h₁) _ hR ⟨hφ.mem_lev.2 ⟨h₁, mem_succ_self _⟩, h₂⟩)

include hA hK hM hAD hDC hd hj hκ hsep hφ hφb hφo in
/-- The relations `≤*` and `<*` of the norm are reducible to `A`. -/
theorem IsPt.norm : WLE (leS j φ A) A ∧ WLE (ltS j φ A) A := by
  have hκo := hκ.ord
  have ho : ∀ x ∈ A, IsOrdinal (φ ‘ x) := fun x hx => .of_mem (value_mem hφ.fn hx)
  constructor
  · refine hA.norm_aux hK hM hAD hDC hd hj hκ hsep hφ hφb hφo (fun β y => y ∈ A ∧ φ ‘ y ∈ β)
      (by clear * -; definability) (fun β hβ S hS => hφ.lt_mem hκ hβ hS) (fun _ _ h => h.1)
      (fun β hβ γ hγ y ⟨h₁, h₂⟩ => ⟨h₁, ?_⟩) fun w => ?_
    · have hβo : IsOrdinal β := .of_mem hβ
      rcases mem_succ_iff.1 hγ with rfl | hγ
      exacts [h₂, hβo.transitive _ hγ _ h₂]
    · rw [mem_leS_iff]
      refine and_congr_right fun _ => and_congr_right fun h₀ => ?_
      by_cases h₁ : nth j w 1 ∈ A
      · simp only [h₁, not_true_eq_false, false_or, true_and, ord_subset_iff (ho _ h₀) (ho _ h₁)]
      · simp [h₁]
  · refine hA.norm_aux hK hM hAD hDC hd hj hκ hsep hφ hφb hφo (fun β y => y ∈ lev φ β)
      (by clear * -; definability) (fun β hβ S hS => ?_) (fun _ _ h => (hφ.mem_lev.1 h).1)
      (fun β hβ γ hγ y h => lev_mono (.of_mem hβ) hγ y h) fun w => ?_
    · have : S = lev φ β := by ext y; exact hS y
      exact this ▸ hφ.mem β hβ
    · rw [mem_ltS_iff]
      refine and_congr_right fun _ => and_congr_right fun h₀ => ?_
      rw [hφ.mem_lev]
      by_cases h₁ : nth j w 1 ∈ A
      · have := ho _ h₀
        have := ho _ h₁
        simp only [h₁, not_true_eq_false, false_or, true_and, mem_succ_iff, not_or]
        rcases IsOrdinal.mem_trichotomy (α := φ ‘ (nth j w 0)) (β := φ ‘ (nth j w 1)) with h | h | h
        · exact iff_of_true h ⟨fun h' => mem_irrefl _ (h' ▸ h), mem_asymm h⟩
        · exact iff_of_false (fun h' => mem_irrefl _ (h ▸ h')) fun h' => h'.1 h.symm
        · exact iff_of_false (mem_asymm h) fun h' => h'.2 h
      · simp [h₁]

/-! ### Subsets of `A` in the class are bounded -/

include hA hK hM hAD hDC hcf hd hj hc hF hκ hsep hφ hφb hφo in
/-- A subset of `A` that is in `K` has bounded norm. -/
theorem IsPt.bounded_of_mem {E : M} (hE : E ⊆ A) (hEK : E ∈ RealOD q) : ∃ α ∈ κ, E ⊆ lev φ α := by
  by_contra! hcon
  have hκo := hκ.ord
  have hjK := OD_subset_RealOD q hj
  obtain ⟨hn₀, hn₁, hd₀, hd₁⟩ := nth_cont hd.coding
  have ho : ∀ x ∈ A, IsOrdinal (φ ‘ x) := fun x hx => .of_mem (value_mem hφ.fn hx)
  -- codes of `z`, `y` with `y <* z`, or `y ∉ E`
  obtain ⟨X, hX⟩ := separation_exists ((ω : M) ^ (ω : M))
    (fun v => rpair j (nth j v 1) (nth j v 0) ∈ ltS j φ A) (by clear * -; definability)
  obtain ⟨Y, hY⟩ := separation_exists ((ω : M) ^ (ω : M)) (fun v => nth j v 1 ∉ E)
    (by clear * -; definability)
  have hYK : Y ∈ RealOD q := hK.closed.mem_of_unique (P := fun Y => ∀ v, v ∈ Y ↔
    v ∈ (ω : M) ^ (ω : M) ∧ nth j v 1 ∉ E) (by clear * - hEK hjK; kdefinability) hY
      fun Y' h' => by ext v; rw [h', hY]
  have hXA : WLE X A := ((hn₁.rpair hd.coding hn₀).wle (by clear * -; definability) hX).trans
    (hA.norm hK hM hAD hDC hd hj hκ hsep hφ hφb hφo).2
  have hW := (hA.union_mem hK hM hAD hDC hcf hd hj hc hF hXA (fun v hv => ((hY v).1 hv).1)
      hYK).compl
  refine hA.nsd (hA.exists_real hK hM hAD hDC hsep hd.coding hjK hW fun z => ?_)
  have key : ∀ z ∈ (ω : M) ^ (ω : M), ∀ y ∈ (ω : M) ^ (ω : M),
      (rpair j z y ∈ ((ω : M) ^ (ω : M)) \ (X ∪ Y) ↔ y ∈ E ∧ z ∈ A ∧ φ ‘ y ∉ φ ‘ z) :=
    fun z hz y hy => by
      have hp := rpair_mem hd.coding hz hy
      rw [mem_sdiff_iff, mem_union_iff, hX, hY, nth_rpair₀ hd.coding hz hy,
        nth_rpair₁ hd.coding hz hy, rpair_mem_ltS hd.coding hy hz]
      simp only [hp, true_and, not_or, not_not]
      constructor
      · rintro ⟨h₁, h₂⟩
        have hyA := hE y h₂
        refine ⟨h₂, ?_⟩
        by_contra h₃
        refine h₁ ⟨hyA, ?_⟩
        by_cases hzA : z ∈ A
        · right; by_contra h₄; exact h₃ ⟨hzA, h₄⟩
        · exact .inl hzA
      · rintro ⟨h₁, h₂, h₃⟩
        exact ⟨fun h => h.2.elim (fun h => h h₂) h₃, h₁⟩
  constructor
  · intro hz
    have hzR := hA.sub z hz
    obtain ⟨y, hyE, hy⟩ := by
      have := hcon _ (value_mem hφ.fn hz)
      rw [subset_def] at this; push Not at this; exact this
    refine ⟨hzR, y, hA.sub y (hE y hyE), (key z hzR y (hA.sub y (hE y hyE))).2 ⟨hyE, hz, fun h =>
        ?_⟩⟩
    exact hy (hφ.mem_lev.2 ⟨hE y hyE, mem_succ_iff.2 (.inr h)⟩)
  · rintro ⟨hz, y, hy, h⟩; exact ((key z hz y hy).1 h).2.1

include hA hK hM hAD hDC hcf hd hj hc hF hκ hsep hφ hφb hφo in
/-- `IsPt.bounded_of_mem` for the image of a set in `K` under a continuous function. -/
lemma IsPt.bounded_image {L P : M} (hL : L ∈ ((ω : M) ^ (ω : M)) ^ ((ω : M) ^ (ω : M)))
    (hLc : Cont L) (hP : P ∈ RealOD q) (h : ∀ w ∈ P, L ‘ w ∈ A) :
    ∃ α ∈ κ, ∀ w ∈ P, L ‘ w ∈ lev φ α := by
  obtain ⟨E, hE⟩ := separation_exists A (fun y => ∃ w ∈ P, y = L ‘ w) (by clear * -; definability)
  have hE' : ∀ y, y ∈ E ↔ ∃ w ∈ P, y = L ‘ w := fun y => (hE y).trans (and_iff_right_of_imp (by
    rintro ⟨w, hw, rfl⟩; exact h w hw))
  have hLK := hK.cont_mem hL hLc
  have hEK : E ∈ RealOD q := hK.closed.mem_of_unique (P := fun E => ∀ y, y ∈ E ↔ ∃ w ∈ P, y = L ‘ w)
    (by clear * - hP hLK; kdefinability) hE' fun E' h' => by ext y; rw [h', hE']
  obtain ⟨α, hα, h'⟩ := hA.bounded_of_mem hK hM hAD hDC hcf hd hj hc hF hκ hsep hφ hφb hφo
    (fun y hy => ((hE y).1 hy).1) hEK
  exact ⟨α, hα, fun w hw => h' _ ((hE' _).2 ⟨w, hw, rfl⟩)⟩

/-! ### Finite unions -/

include hA hK hM hAD hDC hd hj hκ hsep hφ hφb hφo in
/-- For continuous `G`, `G'` such that `G(w) ∈ A` or `G'(w) ∈ A` for all `w`, the set of `w` with
`G(w) ≤* G'(w)` is in `K`. -/
lemma IsPt.compare_mem {G G' P : M} (hG : G ∈ ((ω : M) ^ (ω : M)) ^ ((ω : M) ^ (ω : M)))
    (hGc : Cont G) (hG' : G' ∈ ((ω : M) ^ (ω : M)) ^ ((ω : M) ^ (ω : M))) (hGc' : Cont G')
    (h : ∀ w ∈ (ω : M) ^ (ω : M), G ‘ w ∈ A ∨ G' ‘ w ∈ A)
    (hP : ∀ w, w ∈ P ↔ w ∈ (ω : M) ^ (ω : M) ∧ rpair j (G ‘ w) (G' ‘ w) ∈ leS j φ A) :
    P ∈ RealOD q := by
  have hn := hA.norm hK hM hAD hDC hd hj hκ hsep hφ hφb hφo
  have ho : ∀ x ∈ A, IsOrdinal (φ ‘ x) := fun x hx => .of_mem (h := hκ.ord) (value_mem hφ.fn hx)
  have hPs : P ⊆ (ω : M) ^ (ω : M) := fun w hw => ((hP w).1 hw).1
  have hc₁ := ContFn.of_cont hG hGc
  have hc₂ := ContFn.of_cont hG' hGc'
  refine (hA.mem_iff hM hAD hDC hPs).2 ⟨((hc₁.rpair hd.coding hc₂).wle (by clear * -; definability)
    hP).trans hn.1, ?_⟩
  have hPc : WLE (((ω : M) ^ (ω : M)) \ P) A := by
    refine ((hc₂.rpair hd.coding hc₁).wle (by clear * -; definability) fun w => ?_).trans hn.2
    rw [mem_sdiff_iff]
    refine and_congr_right fun hw => ?_
    have h₁ := value_mem hG hw
    have h₂ := value_mem hG' hw
    rw [hP, and_iff_right hw, rpair_mem_leS hd.coding h₁ h₂, rpair_mem_ltS hd.coding h₂ h₁]
    by_cases ha : G ‘ w ∈ A <;> by_cases hb : G' ‘ w ∈ A
    · simp only [ha, hb, not_true_eq_false, false_or, true_and, ord_subset_iff (ho _ ha) (ho _ hb),
        not_not]
    · simp [ha, hb]
    · simp [ha, hb]
    · exact absurd (h w hw) (by simp [ha, hb])
  have := hPc.compl
  rwa [sdiff_sdiff_reals hPs] at this

include hA hK hM hAD hDC hcf hd hj hc hF hκ hsep hφ hφb hφo in
/-- If `G(w) ∈ A` or `G'(w) ∈ A` for all `w`, there is a common bound for one of the two norms. -/
lemma IsPt.bounded_pair {G G' : M} (hG : G ∈ ((ω : M) ^ (ω : M)) ^ ((ω : M) ^ (ω : M)))
    (hGc : Cont G) (hG' : G' ∈ ((ω : M) ^ (ω : M)) ^ ((ω : M) ^ (ω : M))) (hGc' : Cont G')
    (hor : ∀ w ∈ (ω : M) ^ (ω : M), G ‘ w ∈ A ∨ G' ‘ w ∈ A) :
    ∃ γ ∈ κ, ∀ w ∈ (ω : M) ^ (ω : M), G ‘ w ∈ lev φ γ ∨ G' ‘ w ∈ lev φ γ := by
  have hκo := hκ.ord
  obtain ⟨P, hP⟩ := separation_exists ((ω : M) ^ (ω : M))
    (fun w => rpair j (G ‘ w) (G' ‘ w) ∈ leS j φ A) (by clear * -; definability)
  have hPK := hA.compare_mem hK hM hAD hDC hd hj hκ hsep hφ hφb hφo hG hGc hG' hGc' hor hP
  have hP' : ∀ w ∈ (ω : M) ^ (ω : M),
      (w ∈ P ↔ G ‘ w ∈ A ∧ (G' ‘ w ∉ A ∨ φ ‘ (G ‘ w) ⊆ φ ‘ (G' ‘ w))) := fun w hw => by
    rw [hP, and_iff_right hw, rpair_mem_leS hd.coding (value_mem hG hw) (value_mem hG' hw)]
  obtain ⟨α, hα, h₁⟩ := hA.bounded_image hK hM hAD hDC hcf hd hj hc hF hκ hsep hφ hφb hφo
    hG hGc hPK fun w hw => ((hP' w ((hP w).1 hw).1).1 hw).1
  obtain ⟨β, hβ, h₂⟩ := hA.bounded_image hK hM hAD hDC hcf hd hj hc hF hκ hsep hφ hφb hφo
    hG' hGc' (hK.compl_mem hPK) fun w hw => by
      obtain ⟨hw, hwP⟩ := mem_sdiff_iff.1 hw
      by_contra hn
      exact hwP ((hP' w hw).2 ⟨(hor w hw).resolve_right hn, .inl hn⟩)
  obtain ⟨γ, hγ, hαγ, hβγ⟩ := exists_max hκo hα hβ
  have hγo : IsOrdinal γ := .of_mem hγ
  refine ⟨γ, hγ, fun w hw => ?_⟩
  by_cases hwP : w ∈ P
  · exact .inl (lev_mono hγo hαγ _ (h₁ w hwP))
  · exact .inr (lev_mono hγo hβγ _ (h₂ w (mem_sdiff_iff.2 ⟨hw, hwP⟩)))

include hA hK hM hAD hDC hcf hd hj hc hF hκ hsep hφ hφb hφo in
/-- The union of two sets reducible to `A` is reducible to `A`. -/
theorem IsPt.union_wle {X Y : M} (hX : WLE X A) (hY : WLE Y A) : WLE (X ∪ Y) A := by
  obtain ⟨g, hg, hgc, hgX⟩ := wadgeLE_iff.1 hX
  obtain ⟨g', hg', hgc', hgY⟩ := wadgeLE_iff.1 hY
  have hgK := hK.cont_mem hg hgc
  have hgK' := hK.cont_mem hg' hgc'
  have hκo := hκ.ord
  obtain ⟨χ, hχ, hχl⟩ := hκ.exists_rep_rel hK (U := X ∪ Y)
    (fun α x => g ‘ x ∈ lev φ α ∨ g' ‘ x ∈ lev φ α) (by clear * -; definability)
    (fun α hα S hS => by
      have hL := hφ.mem α hα
      generalize lev φ α = L at hL hS
      exact hK.closed.mem_of_unique (P := fun S => ∀ x, x ∈ S ↔ x ∈ (ω : M) ^ (ω : M) ∧
        (g ‘ x ∈ L ∨ g' ‘ x ∈ L)) (by clear * - hgK hgK' hL; kdefinability) hS
          fun S' h' => by ext x; rw [h', hS]) fun x => by
      rw [mem_union_iff, hgX, hgY, ← and_or_left]
      refine and_congr_right fun _ => ⟨?_, ?_⟩
      · rintro (h | h)
        exacts [⟨_, value_mem hφ.fn h, .inl (hφ.mem_lev.2 ⟨h, mem_succ_self _⟩)⟩,
          ⟨_, value_mem hφ.fn h, .inr (hφ.mem_lev.2 ⟨h, mem_succ_self _⟩)⟩]
      · rintro ⟨α, -, h⟩
        exact h.imp (fun h => (hφ.mem_lev.1 h).1) fun h => (hφ.mem_lev.1 h).1
  refine hA.wle_of_bdd hK hM hAD hDC hd hj hκ hsep hφ hφb hφo hχ fun L hL hLc hLXY => ?_
  have hGv : ∀ w ∈ (ω : M) ^ (ω : M), (compose L g) ‘ w = g ‘ (L ‘ w) := fun w hw =>
    value_compose hL hg hw
  have hGv' : ∀ w ∈ (ω : M) ^ (ω : M), (compose L g') ‘ w = g' ‘ (L ‘ w) := fun w hw =>
    value_compose hL hg' hw
  obtain ⟨γ, hγ, h⟩ := hA.bounded_pair hK hM hAD hDC hcf hd hj hc hF hκ hsep hφ hφb hφo
    (compose_function hL hg) (Cont.comp hL hg hLc hgc) (compose_function hL hg')
    (Cont.comp hL hg' hLc hgc') fun w hw => by
      rw [hGv w hw, hGv' w hw]
      exact (mem_union_iff.1 (hLXY w hw)).imp (fun h => ((hgX _).1 h).2) fun h => ((hgY _).1 h).2
  refine ⟨γ, hγ, fun w hw => hχl γ hγ _ (value_mem hL hw) ?_⟩
  rw [← hGv w hw, ← hGv' w hw]; exact h w hw

end F
end ADPlus
