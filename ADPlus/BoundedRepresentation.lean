import ADPlus.MixedUnions

/-!
# Bounded representations

A representation `φ : X → κ` is bounded (`IsBdd`) if the image of every continuous function into `X`
is contained in some `lev φ α`.

* `IsPt.exists_bdd`: `A` has a bounded representation, with values onto `κ`.
* `IsPt.not_bdd_compl`: the complement of `A` has none.
* `IsPt.wle_of_bdd`: a set with a bounded representation is reducible to `A`.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {K : Set M}

/-! ### Images of `ℝ` under continuous functions -/

/-- A continuous definable operation is given by a continuous function in the model. -/
lemma ContFn.exists_cont {L : M → M} (h : ContFn L) (hL : ℒₛₑₜ-function₁ L) :
    ∃ f ∈ ((ω : M) ^ (ω : M)) ^ ((ω : M) ^ (ω : M)), Cont f ∧ ∀ x ∈ (ω : M) ^ (ω : M),
      f ‘ x = L x := by
  obtain ⟨f, hf, hfr⟩ := exists_graph (X := (ω : M) ^ (ω : M)) (Y := (ω : M) ^ (ω : M)) L hL h.mem
  have hv : ∀ x ∈ (ω : M) ^ (ω : M), f ‘ x = L x := fun x hx => value_eq hf ((hfr _ _).2 ⟨hx, rfl⟩)
  refine ⟨f, hf, fun p hp n hn => ?_, hv⟩
  obtain ⟨k, hk, h'⟩ := h.cont p hp n hn
  exact ⟨k, hk, fun q hq hqp => by rw [hv q hq, hv p hp]; exact h' q hq hqp⟩

lemma ContFn.of_cont {f : M} (hf : f ∈ ((ω : M) ^ (ω : M)) ^ ((ω : M) ^ (ω : M))) (hc : Cont f) :
    ContFn (fun x => f ‘ x) := ⟨fun _ hx => value_mem hf hx, hc⟩

/-- The bound for operations given in Lean. -/
lemma IsBdd.apply {κ φ X : M} (h : IsBdd κ φ X) {L : M → M} (hL : ContFn L) (hLd : ℒₛₑₜ-function₁ L)
    (hX : ∀ w ∈ (ω : M) ^ (ω : M), L w ∈ X) :
    ∃ α ∈ κ, ∀ w ∈ (ω : M) ^ (ω : M), L w ∈ lev φ α := by
  obtain ⟨f, hf, hfc, hv⟩ := hL.exists_cont hLd
  obtain ⟨α, hα, h'⟩ := h f hf hfc fun w hw => by rw [hv w hw]; exact hX w hw
  exact ⟨α, hα, fun w hw => by rw [← hv w hw]; exact h' w hw⟩

/-- The set of values of the continuous relation coded by the real `x`. -/
noncomputable def img (e x : M) : M := {y ∈ (ω : M) ^ (ω : M) ;
  ∃ w ∈ (ω : M) ^ (ω : M), Forces (subsetOf e modSet x) w y}
lemma mem_img_iff {e x y : M} : y ∈ img e x ↔ y ∈ (ω : M) ^ (ω : M) ∧
    ∃ w ∈ (ω : M) ^ (ω : M), Forces (subsetOf e modSet x) w y := by simp only [img, mem_sep_iff]
instance img_kdefinable {K : Set M} : KFun₂ K (img : M → M → M) := by
  refine KFun.of_mem ?_
  have : KDef₃ K fun y e x : M => y ∈ (ω : M) ^ (ω : M) ∧
    ∃ w ∈ (ω : M) ^ (ω : M), Forces (subsetOf e modSet x) w y := by kdefinability
  exact this.of_iff fun v => mem_img_iff
instance img_definable : ℒₛₑₜ-function₂[M] img := KDef.definable (K := (∅ : Set M)) inferInstance

/-- Every image of `ℝ` under a continuous function is `img e x` for some `x`. -/
lemma exists_img {e L : M} (he : IsEnum e (modSet : M))
    (hL : L ∈ ((ω : M) ^ (ω : M)) ^ ((ω : M) ^ (ω : M))) (hc : Cont L) :
    ∃ x ∈ (ω : M) ^ (ω : M), ∀ y, y ∈ img e x ↔ ∃ w ∈ (ω : M) ^ (ω : M), y = L ‘ w := by
  obtain ⟨S, hS⟩ := exists_modulus L
  obtain ⟨x, hx, hxS⟩ := exists_subsetOf he (S := S) fun p hp => ((hS p).1 hp).1
  refine ⟨x, hx, fun y => ?_⟩
  rw [mem_img_iff, ← hxS]
  constructor
  · rintro ⟨hy, w, hw, h⟩; exact ⟨w, hw, (forces_modulus_iff hL hc hS hw hy).1 h⟩
  · rintro ⟨w, hw, rfl⟩
    have := value_mem hL hw
    exact ⟨this, w, hw, (forces_modulus_iff hL hc hS hw this).2 rfl⟩

/-- The two components of a coded pair are continuous and definable operations. -/
lemma nth_cont {j : M} (hj : IsCoding j) : ContFn (fun w : M => nth j w 0) ∧
    ContFn (fun w : M => nth j w 1) ∧ (ℒₛₑₜ-function₁ (fun w : M => nth j w 0)) ∧
      (ℒₛₑₜ-function₁ (fun w : M => nth j w 1)) :=
  ⟨ContFn.nth hj zero_mem_ω, ContFn.nth hj one_mem_ω, by clear * -; definability,
    by clear * -; definability⟩

/-! ### Universal quantifiers -/

/-- Sets with bounded representations are closed under universal quantifiers over the reals. -/
theorem exists_bdd_forall {κ ψ W U j : M} (hκ : IsAdd K κ) (hK : IsCutClass K) (hj : IsCoding j)
    (hjK : j ∈ K) (hψ : KRep K κ ψ W) (hb : IsBdd κ ψ W) (hU : ∀ z, z ∈ U ↔ z ∈ (ω : M) ^ (ω : M) ∧
      ∀ y ∈ (ω : M) ^ (ω : M), rpair j z y ∈ W) : ∃ φ, KRep K κ φ U ∧ IsBdd κ φ U := by
  obtain ⟨hn₀, hn₁, hd₀, hd₁⟩ := nth_cont hj
  obtain ⟨φ, hφ, hφl⟩ := hκ.exists_rep_rel hK (U := U)
    (fun α z => ∀ y ∈ (ω : M) ^ (ω : M), rpair j z y ∈ lev ψ α) (by clear * -; definability)
    (fun α hα S hS => by
      have hL := hψ.mem α hα
      generalize lev ψ α = L at hL hS
      exact hK.closed.mem_of_unique (P := fun S => ∀ x, x ∈ S ↔ x ∈ (ω : M) ^ (ω : M) ∧
        ∀ y ∈ (ω : M) ^ (ω : M), rpair j x y ∈ L) (by clear * - hL hjK; kdefinability) hS
          fun S' h' => by ext x; rw [h', hS]) fun z => by
      rw [hU]
      refine and_congr_right fun hz => ⟨fun h => ?_, fun ⟨α, _, h⟩ y hy =>
          (hψ.mem_lev.1 (h y hy)).1⟩
      -- `{z} × ℝ` is an image
      exact hb.apply ((ContFn.const hz).rpair hj ContFn.id) (by clear * -; definability) h
  refine ⟨φ, hφ, fun L hL hLc hLU => ?_⟩
  obtain ⟨α, hα, h⟩ := hb.apply (L := fun v => rpair j (L ‘ (nth j v 0)) (nth j v 1))
    (((ContFn.of_cont hL hLc).comp hn₀ hd₀).rpair hj hn₁) (by clear * -; definability)
    fun v hv => ((hU _).1 (hLU _ (nth_mem hj hv zero_mem_ω))).2 _ (nth_mem hj hv one_mem_ω)
  refine ⟨α, hα, fun w hw => hφl α hα _ (value_mem hL hw) fun y hy => ?_⟩
  have := h _ (rpair_mem hj hw hy)
  rwa [nth_rpair₀ hj hw hy, nth_rpair₁ hj hw hy] at this

section F
variable {q j c F ρ lam κ A φ : M} (hA : IsPt (RealOD q) ρ lam A) (hK : IsCutClass (RealOD q))
  (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) (hcf : UncountableCof lam) (hd : IsDegSys j c F)
  (hj : j ∈ OD q) (hc : c ∈ OD q) (hF : F ∈ OD q) (hκ : IsAdd (RealOD q) κ)

/-! ### `A` has a bounded representation -/

include hA hK hM hAD hDC hcf hd hj hc hF in
/-- The set of codes of images contained in `A` is reducible to `A`. -/
lemma IsPt.codes_wle (hsep : SepProp (RealOD q) (((ω : M) ^ (ω : M)) \ A)) {e S : M}
    (he : e ∈ RealOD q) (hS : ∀ x, x ∈ S ↔ x ∈ (ω : M) ^ (ω : M) ∧ img e x ⊆ A) : WLE S A := by
  have hjK := OD_subset_RealOD q hj
  obtain ⟨hn₀, hn₁, hd₀, hd₁⟩ := nth_cont hd.coding
  obtain ⟨X, hX⟩ := separation_exists ((ω : M) ^ (ω : M)) (fun v => nth j v 1 ∈ A)
    (by clear * -; definability)
  obtain ⟨Y, hY⟩ := separation_exists ((ω : M) ^ (ω : M)) (fun v => nth j v 1 ∉ img e (nth j v 0))
    (by clear * -; definability)
  have hYK : Y ∈ RealOD q := hK.closed.mem_of_unique (P := fun Y => ∀ v, v ∈ Y ↔
    v ∈ (ω : M) ^ (ω : M) ∧ nth j v 1 ∉ img e (nth j v 0)) (by clear * - he hjK; kdefinability) hY
      fun Y' h' => by ext v; rw [h', hY]
  have hW := hA.union_mem hK hM hAD hDC hcf hd hj hc hF (hn₁.wle hd₁ hX)
    (fun v hv => ((hY v).1 hv).1) hYK
  refine hA.forall_real hK hM hAD hDC hsep hd.coding hjK hW fun x => ?_
  rw [hS]
  refine and_congr_right fun hx => ?_
  have key : ∀ y ∈ (ω : M) ^ (ω : M), (rpair j x y ∈ X ∪ Y ↔ y ∈ A ∨ y ∉ img e x) := fun y hy => by
    rw [mem_union_iff, hX, hY, nth_rpair₀ hd.coding hx hy, nth_rpair₁ hd.coding hx hy]
    simp only [rpair_mem hd.coding hx hy, true_and]
  constructor
  · intro h y hy
    rw [key y hy]
    by_cases hyi : y ∈ img e x
    exacts [.inl (h y hyi), .inr hyi]
  · intro h y hy
    have hyR := (mem_img_iff.1 hy).1
    exact ((key y hyR).1 (h y hyR)).resolve_right fun h => h hy

include hA hK hM hAD hDC hcf hd hj hc hF hκ in
/-- `A` has a bounded representation with values onto `κ`. -/
theorem IsPt.exists_bdd (hsep : SepProp (RealOD q) (((ω : M) ^ (ω : M)) \ A)) :
    ∃ φ, KRep (RealOD q) κ φ A ∧ IsBdd κ φ A ∧ ∀ α ∈ κ, ∃ x ∈ A, φ ‘ x = α := by
  obtain ⟨e, heK, he⟩ := hK.enum
  obtain ⟨S, hS⟩ := separation_exists ((ω : M) ^ (ω : M)) (fun x => img e x ⊆ A)
    (by clear * -; definability)
  obtain ⟨χ, hχ⟩ := hA.exists_rep hK hM hAD hDC hcf hd hj hc hF hκ
    (hA.codes_wle hK hM hAD hDC hcf hd hj hc hF hsep heK hS)
  -- the set of stage `α` is the union of the images with codes of norm at most `α`
  have himg : ∀ L ∈ ((ω : M) ^ (ω : M)) ^ ((ω : M) ^ (ω : M)), Cont L →
      (∀ w ∈ (ω : M) ^ (ω : M), L ‘ w ∈ A) → ∃ α ∈ κ, ∀ w ∈ (ω : M) ^ (ω : M),
        ∃ x ∈ lev χ α, L ‘ w ∈ img e x := fun L hL hLc hLA => by
    obtain ⟨x, hx, hxL⟩ := exists_img he hL hLc
    have hxS : x ∈ S := (hS x).2 ⟨hx, fun y hy => by
      obtain ⟨w, hw, rfl⟩ := (hxL y).1 hy; exact hLA w hw⟩
    exact ⟨_, value_mem hχ.fn hxS, fun w hw => ⟨x, hχ.mem_lev.2 ⟨hxS, mem_succ_self _⟩,
      (hxL _).2 ⟨w, hw, rfl⟩⟩⟩
  obtain ⟨φ, hφ, hφl⟩ := hκ.exists_rep_rel hK (U := A) (fun α y => ∃ x ∈ lev χ α, y ∈ img e x)
    (by clear * -; definability) (fun α hα T hT => by
      have hL := hχ.mem α hα
      generalize lev χ α = L at hL hT
      exact hK.closed.mem_of_unique (P := fun T => ∀ y, y ∈ T ↔ y ∈ (ω : M) ^ (ω : M) ∧
        ∃ x ∈ L, y ∈ img e x) (by clear * - hL heK; kdefinability) hT
          fun T' h' => by ext y; rw [h', hT]) fun y => by
      constructor
      · intro hy
        have hyR := hA.sub y hy
        obtain ⟨f, hf, hfc, hv⟩ := (ContFn.const hyR).exists_cont (by definability)
        obtain ⟨α, hα, h⟩ := himg f hf hfc fun w hw => by rw [hv w hw]; exact hy
        have := h y hyR
        rw [hv y hyR] at this; exact ⟨hyR, α, hα, this⟩
      · rintro ⟨-, α, -, x, hx, hyx⟩; exact ((hS x).1 (hχ.mem_lev.1 hx).1).2 y hyx
  have hφb : IsBdd κ φ A := fun L hL hLc hLA => by
    obtain ⟨α, hα, h⟩ := himg L hL hLc hLA
    exact ⟨α, hα, fun w hw => hφl α hα _ (value_mem hL hw) (h w hw)⟩
  obtain ⟨ψ, hψ, hon, hlev⟩ := hφ.exists_onto hκ hA.self_not_mem
  refine ⟨ψ, hψ, fun L hL hLc hLA => ?_, hon⟩
  obtain ⟨α, hα, h⟩ := hφb L hL hLc hLA
  exact ⟨α, hα, fun w hw => hlev α hα _ (h w hw)⟩

variable (hsep : SepProp (RealOD q) (((ω : M) ^ (ω : M)) \ A)) (hφ : KRep (RealOD q) κ φ A)
  (hφb : IsBdd κ φ A) (hφo : ∀ α ∈ κ, ∃ x ∈ A, φ ‘ x = α)

/-! ### The complement of `A` has no bounded representation -/

include hA hM hAD hDC hd hκ hφ hφb hφo in
/-- Every set `X` with a representation is `{z : ∃ x ∈ A, τ(x) * z ∈ A}` for
some strategy `τ`, where `y * z = LII c y z`. Player I plays `x` and player II plays `y`; player II
wins if `x ∉ A`, or if `y` reduces to `A` a set between the set of stage `φ(x)` of `X` and `X`. -/
theorem IsPt.exists_uniform {X ψ : M} (hψ : KRep (RealOD q) κ ψ X) : ∃ τ ∈ (ω : M) ^ (ω : M),
    ∀ z ∈ (ω : M) ^ (ω : M), (z ∈ X ↔ ∃ x ∈ (ω : M) ^ (ω : M), x ∈ A ∧ LII c (LII c τ x) z ∈ A) :=
        by
  have hκo := hκ.ord
  rcases hAD.functional hM hd.seq hd.inj (fun x y => x ∈ A ∧ ¬ ∀ z ∈ (ω : M) ^ (ω : M),
      (z ∈ lev ψ (φ ‘ x) → LII c y z ∈ A) ∧ (LII c y z ∈ A → z ∈ X))
      (by clear * -; definability) with ⟨s, hs, hw⟩ | ⟨τ, hτ, hw⟩
  · -- a strategy of player I has an image in `A`, hence bounded, and a code of a stage defeats it
    exfalso
    obtain ⟨α, hα, h⟩ := hφb.apply ((ContFn.const hs).LI hd.seq ContFn.id (by definability))
      (by clear * -; definability) fun w hw' => (hw w hw').2.1
    have hL := (hA.mem_iff hM hAD hDC fun z hz => hψ.sub z (hψ.mem_lev.1 hz).1).1 (hψ.mem α hα)
    obtain ⟨t, ht, htz⟩ := hA.exists_LII hM hAD hd.seq hd.inj hL.1
    refine (hw t ht).2.2 fun z hz => ⟨fun hzl => (htz z hz).1 ?_, fun h' =>
      (hψ.mem_lev.1 ((htz z hz).2 h')).1⟩
    exact lev_mono (.of_mem hα) (hφ.mem_lev.1 (h t ht)).2 z hzl
  · refine ⟨τ, hτ, fun z hz => ⟨fun hzX => ?_, fun ⟨x, hx, hxA, h⟩ => ?_⟩⟩
    · obtain ⟨x, hxA, hx⟩ := hφo _ (value_mem hψ.fn hzX)
      have := (hw x (hA.sub x hxA)).2
      push Not at this
      refine ⟨x, hA.sub x hxA, hxA, (this hxA z hz).1 (hψ.mem_lev.2 ⟨hzX, ?_⟩)⟩
      rw [hx]; exact mem_succ_self _
    · have := (hw x hx).2
      push Not at this
      exact (this hxA z hz).2 h

include hA hK hM hAD hDC hd hj hκ hsep hφ hφb hφo in
/-- The complement of `A` has no bounded representation. -/
theorem IsPt.not_bdd_compl : ¬ ∃ ψ, KRep (RealOD q) κ ψ (((ω : M) ^ (ω : M)) \ A) ∧
    IsBdd κ ψ (((ω : M) ^ (ω : M)) \ A) := by
  rintro ⟨ψ, hψ, hψb⟩
  have hjK := OD_subset_RealOD q hj
  obtain ⟨hn₀, hn₁, hd₀, hd₁⟩ := nth_cont hd.coding
  -- the set `Q = {z : ∀ y, z * ⟨z, y⟩ ∉ A}` has a bounded representation
  have hdiag : ContFn (fun v => LII c (nth j v 0) v) :=
    hn₀.LII hd.seq ContFn.id (by definability)
  obtain ⟨g, hg, hgc, hgv⟩ := hdiag.exists_cont (by clear * -; definability)
  obtain ⟨B, hB⟩ := separation_exists ((ω : M) ^ (ω : M))
    (fun v => g ‘ v ∈ ((ω : M) ^ (ω : M)) \ A) (by clear * -; definability)
  obtain ⟨ψ₁, hψ₁, hψb₁⟩ := exists_bdd_preimage hK hg hgc hB hψ hψb
  obtain ⟨Q, hQ⟩ := separation_exists ((ω : M) ^ (ω : M))
    (fun z => ∀ y ∈ (ω : M) ^ (ω : M), rpair j z y ∈ B) (by clear * -; definability)
  obtain ⟨ψ₂, hψ₂, -⟩ := exists_bdd_forall hκ hK hd.coding hjK hψ₁ hψb₁ hQ
  -- so it is a projection of a set `G` reducible to `A`
  obtain ⟨τ, hτ, hτQ⟩ := hA.exists_uniform hM hAD hDC hd hκ hφ hφb hφo hψ₂
  obtain ⟨G₀, hG₀⟩ := separation_exists ((ω : M) ^ (ω : M)) (fun v => nth j v 1 ∈ A)
    (by clear * -; definability)
  obtain ⟨G₁, hG₁⟩ := separation_exists ((ω : M) ^ (ω : M))
    (fun v => LII c (LII c τ (nth j v 1)) (nth j v 0) ∈ A) (by clear * -; definability)
  have hG := hA.inter_wle hK hM hAD hDC hsep hd.coding hjK (hn₁.wle hd₁ hG₀)
    ((((ContFn.const hτ).LII hd.seq hn₁ hd₁).LII hd.seq hn₀ hd₀).wle
      (by clear * -; definability) hG₁)
  obtain ⟨x₀, hx₀, hG'⟩ := hA.exists_LII hM hAD hd.seq hd.inj hG
  -- diagonalization at the code `x₀` of `G`
  have h₁ : x₀ ∈ Q ↔ ∃ y ∈ (ω : M) ^ (ω : M), rpair j x₀ y ∈ G₀ ∩ G₁ := by
    rw [hτQ x₀ hx₀]
    refine exists_congr fun y => and_congr_right fun hy => ?_
    rw [mem_inter_iff, hG₀, hG₁, nth_rpair₀ hd.coding hx₀ hy, nth_rpair₁ hd.coding hx₀ hy]
    simp only [rpair_mem hd.coding hx₀ hy, true_and]
  have h₂ : x₀ ∈ Q ↔ ∀ y ∈ (ω : M) ^ (ω : M), rpair j x₀ y ∉ G₀ ∩ G₁ := by
    rw [hQ, and_iff_right hx₀]
    refine forall₂_congr fun y hy => ?_
    have hp := rpair_mem hd.coding hx₀ hy
    rw [hB, and_iff_right hp, hgv _ hp, nth_rpair₀ hd.coding hx₀ hy, mem_sdiff_iff, hG' _ hp]
    exact and_iff_right (LII_mem hd.seq hx₀ hp)
  by_cases h : x₀ ∈ Q
  · obtain ⟨y, hy, hyG⟩ := h₁.1 h; exact h₂.1 h y hy hyG
  · exact h (h₂.2 fun y hy hyG => h (h₁.2 ⟨y, hy, hyG⟩))

/-! ### Sets with a bounded representation are reducible to `A` -/

include hA hK hM hAD hDC hd hj hκ hsep hφ hφb hφo in
/-- A set with a bounded representation is reducible to `A`. -/
theorem IsPt.wle_of_bdd {X ψ : M} (hψ : KRep (RealOD q) κ ψ X) (hψb : IsBdd κ ψ X) : WLE X A := by
  by_contra hcon
  obtain ⟨g, hg, hgc, hgA⟩ := wadgeLE_iff.1 (hA.wle_compl hM hAD hψ.sub hcon)
  exact hA.not_bdd_compl hK hM hAD hDC hd hj hκ hsep hφ hφb hφo
    (exists_bdd_preimage hK hg hgc hgA hψ hψb)

end F
end ADPlus
