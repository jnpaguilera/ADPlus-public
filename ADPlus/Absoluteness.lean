import ADPlus.InnerModel

/-!
# Absoluteness, and `L(D, ℝ)` as the least inner model

Let `K` be a transitive class of a model `M` of ZF such that `K`, as a structure, satisfies ZF. We
show that `K` and `M` agree on the basic operations of set theory, on `ω`, on transitive closures
and on the levels of the constructible hierarchy. No definability of `K` is needed. Consequences:

* `inLReal_inner_iff`: if `K` also contains `D`, `ℝ` and all ordinals, it computes `L(D, ℝ)`
  correctly;
* `InLReal.mem_of_transitive`: such a `K` contains `L(D, ℝ)`, which is therefore the least
  transitive class that contains `D`, `ℝ` and all ordinals and satisfies ZF. This description does
  not mention the hierarchy, so it justifies the definition of `L(D, ℝ)`;
* `LReal.inLReal`: `L(D, ℝ)` satisfies `V = L(D, ℝ)`.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M]

/-- `K` is a transitive class. -/
class IsTransClass (K : Set M) : Prop where
  trans : ∀ {x y : M}, x ∈ K → y ∈ x → y ∈ K

namespace Inner

variable {K : Set M} [hK : IsTransClass K]

lemma mem_of_mem_val (x : Inner K) {y : M} (hy : y ∈ x.val) : y ∈ K :=
  IsTransClass.trans x.property hy

variable [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Two sets agree if they have the same elements in `K`, provided the elements of the second are
in `K`. -/
lemma val_eq_of {x : Inner K} {y : M} (h : ∀ z : Inner K, z ∈ x ↔ z.val ∈ y) (hy : ∀ z ∈ y, z ∈ K) :
    x.val = y := by
  ext z
  constructor
  · intro hz
    exact (h ⟨z, x.mem_of_mem_val hz⟩).1 (mem_iff.2 hz)
  · intro hz
    exact mem_iff.1 ((h ⟨z, hy z hz⟩).2 hz)

omit [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
lemma subset_iff {x y : Inner K} : x ⊆ y ↔ x.val ⊆ y.val :=
  ⟨fun h z hz => mem_iff.1 (h ⟨z, x.mem_of_mem_val hz⟩ (mem_iff.2 hz)),
    fun h z hz => mem_iff.2 (h z.val (mem_iff.1 hz))⟩

variable [Nonempty (Inner K)] [(Inner K)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[simp] lemma val_empty : (∅ : Inner K).val = ∅ :=
  val_eq_of (by simp) (by simp)

@[simp] lemma val_doubleton (x y : Inner K) : (doubleton x y).val = doubleton x.val y.val :=
  val_eq_of (by simp [← val_inj]) fun z hz => by
    rcases mem_doubleton_iff.1 hz with rfl | rfl
    exacts [x.property, y.property]

@[simp] lemma val_singleton (x : Inner K) : ({x} : Inner K).val = {x.val} := val_doubleton x x

@[simp] lemma val_sUnion (x : Inner K) : (⋃ˢ x).val = ⋃ˢ x.val := by
  refine val_eq_of (fun z => ?_) fun z hz => ?_
  · simp only [mem_sUnion_iff]
    exact ⟨fun ⟨y, hy, hz⟩ => ⟨y.val, mem_iff.1 hy, mem_iff.1 hz⟩,
      fun ⟨y, hy, hz⟩ => ⟨⟨y, x.mem_of_mem_val hy⟩, mem_iff.2 hy, mem_iff.2 hz⟩⟩
  · obtain ⟨y, hy, hz⟩ := mem_sUnion_iff.1 hz
    exact mem_of_mem_val ⟨y, x.mem_of_mem_val hy⟩ hz

@[simp] lemma val_union (x y : Inner K) : (x ∪ y).val = x.val ∪ y.val := by
  rw [union_def, val_sUnion, val_doubleton, ← union_def]

@[simp] lemma val_insert (x y : Inner K) : (insert x y : Inner K).val = insert x.val y.val := by
  rw [insert_def, val_union, val_singleton, ← insert_def]

@[simp] lemma val_succ (x : Inner K) : (succ x).val = succ x.val := by simp [succ]

@[simp] lemma val_sdiff (x y : Inner K) : (x \ y).val = x.val \ y.val :=
  val_eq_of (by simp [mem_iff]) fun _ hz => x.mem_of_mem_val (mem_sdiff_iff.1 hz).1

@[simp] lemma val_kpair (x y : Inner K) : (⟨x, y⟩ₖ : Inner K).val = ⟨x.val, y.val⟩ₖ := by
  simp [kpair_eq_doubleton]

omit [Nonempty (Inner K)] [(Inner K)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
/-- The components of an ordered pair in `K` are in `K`. -/
lemma of_kpair {x y : M} (h : (⟨x, y⟩ₖ : M) ∈ K) : x ∈ K ∧ y ∈ K := by
  have h' : ({x, y} : M) ∈ K := IsTransClass.trans h (by simp [kpair])
  exact ⟨IsTransClass.trans h' (by simp), IsTransClass.trans h' (by simp)⟩

@[simp] lemma val_prod (x y : Inner K) : (x ×ˢ y).val = x.val ×ˢ y.val := by
  refine val_eq_of (fun z => ?_) fun z hz => ?_
  · simp only [mem_prod_iff]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a.val, mem_iff.1 ha, b.val, mem_iff.1 hb, by simp⟩
    · rintro ⟨a, ha, b, hb, hz⟩
      exact ⟨⟨a, x.mem_of_mem_val ha⟩, mem_iff.2 ha, ⟨b, y.mem_of_mem_val hb⟩, mem_iff.2 hb,
        val_inj.1 (by simpa using hz)⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.1 hz
    simpa using (⟨⟨a, x.mem_of_mem_val ha⟩, ⟨b, y.mem_of_mem_val hb⟩⟩ₖ : Inner K).property

lemma kpair_mem_iff' {x y z : Inner K} : (⟨x, y⟩ₖ : Inner K) ∈ z ↔ ⟨x.val, y.val⟩ₖ ∈ z.val := by
  rw [mem_iff, val_kpair]

@[simp] lemma val_domain (x : Inner K) : (domain x).val = domain x.val := by
  refine val_eq_of (fun z => ?_) fun z hz => ?_
  · simp only [mem_domain_iff, kpair_mem_iff']
    exact ⟨fun ⟨y, hy⟩ => ⟨y.val, hy⟩,
      fun ⟨y, hy⟩ => ⟨⟨y, (of_kpair (x.mem_of_mem_val hy)).2⟩, hy⟩⟩
  · obtain ⟨y, hy⟩ := mem_domain_iff.1 hz
    exact (of_kpair (x.mem_of_mem_val hy)).1

@[simp] lemma val_range (x : Inner K) : (range x).val = range x.val := by
  refine val_eq_of (fun z => ?_) fun z hz => ?_
  · simp only [mem_range_iff, kpair_mem_iff']
    exact ⟨fun ⟨y, hy⟩ => ⟨y.val, hy⟩,
      fun ⟨y, hy⟩ => ⟨⟨y, (of_kpair (x.mem_of_mem_val hy)).1⟩, hy⟩⟩
  · obtain ⟨y, hy⟩ := mem_range_iff.1 hz
    exact (of_kpair (x.mem_of_mem_val hy)).2

@[simp] lemma val_sndOp (x y : Inner K) : (sndOp x y).val = sndOp x.val y.val := by
  refine val_eq_of (fun z => ?_) fun z hz => ?_
  · simp only [mem_sndOp_iff]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a.val, mem_iff.1 ha, b.val, mem_iff.1 hb, by simp⟩
    · rintro ⟨a, ha, b, hb, hz⟩
      exact ⟨⟨a, x.mem_of_mem_val ha⟩, mem_iff.2 ha, ⟨b, y.mem_of_mem_val hb⟩, mem_iff.2 hb,
        val_inj.1 (by simpa using hz)⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := mem_sndOp_iff.1 hz
    simpa using (⟨⟨⟨a, x.mem_of_mem_val ha⟩, ⟨b, y.mem_of_mem_val hb⟩⟩ₖ,
      ⟨b, y.mem_of_mem_val hb⟩⟩ₖ : Inner K).property

@[simp] lemma val_liftOp (x y : Inner K) : (liftOp x y).val = liftOp x.val y.val := by
  refine val_eq_of (fun z => ?_) fun z hz => ?_
  · simp only [mem_liftOp_iff, kpair_mem_iff']
    constructor
    · rintro ⟨a, b, hb, c, hac, rfl⟩
      exact ⟨a.val, b.val, mem_iff.1 hb, c.val, hac, by simp⟩
    · rintro ⟨a, b, hb, c, hac, hz⟩
      have hac' := of_kpair (x.mem_of_mem_val hac)
      exact ⟨⟨a, hac'.1⟩, ⟨b, y.mem_of_mem_val hb⟩, mem_iff.2 hb, ⟨c, hac'.2⟩, hac,
        val_inj.1 (by simpa using hz)⟩
  · obtain ⟨a, b, hb, c, hac, rfl⟩ := mem_liftOp_iff.1 hz
    have hac' := of_kpair (x.mem_of_mem_val hac)
    simpa using (⟨⟨⟨a, hac'.1⟩, ⟨b, y.mem_of_mem_val hb⟩⟩ₖ, ⟨c, hac'.2⟩⟩ₖ : Inner K).property

@[simp] lemma val_memOp (x y : Inner K) : (memOp x y).val = memOp x.val y.val := by
  refine val_eq_of (fun z => ?_) fun z hz => ?_
  · simp only [mem_memOp_iff, mem_iff, val_kpair]
    constructor
    · rintro ⟨b, c, hb, hc, hbc⟩
      exact ⟨b.val, c.val, hb, hc, hbc⟩
    · rintro ⟨b, c, hb, hc, hbc⟩
      exact ⟨⟨b, (of_kpair (x.mem_of_mem_val hb)).2⟩, ⟨c, (of_kpair (y.mem_of_mem_val hc)).2⟩,
        hb, hc, hbc⟩
  · obtain ⟨b, c, hb, -, -⟩ := mem_memOp_iff.1 hz
    exact (of_kpair (x.mem_of_mem_val hb)).1

lemma isOp_iff {z x y : Inner K} : IsOp z x y ↔ IsOp z.val x.val y.val := by
  simp only [IsOp, ← val_inj, val_doubleton, val_sUnion, val_sdiff, val_prod, val_domain, val_sndOp,
    val_liftOp, val_memOp]

/-- The values of the operations at elements of `K` are in `K`. -/
lemma mem_of_isOp {z : M} {x y : Inner K} (h : IsOp z x.val y.val) : z ∈ K := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact x.property
  · exact val_doubleton x y ▸ (doubleton x y).property
  · exact val_sUnion x ▸ (⋃ˢ x).property
  · exact val_sdiff x y ▸ (x \ y).property
  · exact val_prod x y ▸ (x ×ˢ y).property
  · exact val_domain x ▸ (domain x).property
  · exact val_sndOp x y ▸ (sndOp x y).property
  · exact val_liftOp x y ▸ (liftOp x y).property
  · exact val_memOp x y ▸ (memOp x y).property

@[simp] lemma val_step (s : Inner K) : (step s).val = step s.val := by
  refine val_eq_of (fun z => ?_) fun z hz => ?_
  · simp only [mem_step_iff]
    constructor
    · rintro ⟨x, hx, y, hy, h⟩
      exact ⟨x.val, by simpa using mem_iff.1 hx, y.val, by simpa using mem_iff.1 hy, isOp_iff.1 h⟩
    · rintro ⟨x, hx, y, hy, h⟩
      rw [← val_succ] at hx hy
      exact ⟨⟨x, mem_of_mem_val _ hx⟩, mem_iff.2 hx, ⟨y, mem_of_mem_val _ hy⟩, mem_iff.2 hy,
        isOp_iff.2 h⟩
  · obtain ⟨x, hx, y, hy, h⟩ := mem_step_iff.1 hz
    rw [← val_succ] at hx hy
    exact mem_of_isOp (x := ⟨x, mem_of_mem_val _ hx⟩) (y := ⟨y, mem_of_mem_val _ hy⟩) h

/-- A transitive class satisfying ZF has the same `ω`. -/
@[simp] lemma val_ω : (ω : Inner K).val = ω := by
  have hind : SetTheory.IsInductive (ω : Inner K).val := by
    refine ⟨by simpa using mem_iff.1 (empty_mem_ω (V := Inner K)), fun y hy => ?_⟩
    have := ω_succ_closed (V := Inner K) (x := ⟨y, mem_of_mem_val _ hy⟩) (mem_iff.2 hy)
    simpa using mem_iff.1 this
  refine subset_antisymm (fun n hn => ?_) hind.ω_subset
  by_contra hnω
  -- a minimal element of `ω` of `K` outside `ω` of `M`
  have : IsNonempty ((ω : Inner K).val \ ω) := ⟨n, by simp [hn, hnω]⟩
  obtain ⟨m, hm, hmin⟩ := SetTheory.foundation ((ω : Inner K).val \ ω)
  obtain ⟨hmK, hmω⟩ := mem_sdiff_iff.1 hm
  have hcases : ∀ m ∈ (ω : Inner K), m = ∅ ∨ ∃ l ∈ (ω : Inner K), m = succ l := by
    apply naturalNumber_induction
    · definability
    · exact .inl rfl
    · exact fun l hl _ => .inr ⟨l, hl, rfl⟩
  rcases hcases ⟨m, mem_of_mem_val _ hmK⟩ (mem_iff.2 hmK) with h | ⟨l, hl, h⟩
  · have h' : m = ∅ := by simpa [← val_inj] using h
    exact hmω (h' ▸ empty_mem_ω)
  · have h' : m = succ l.val := by simpa [← val_inj] using h
    have hlω : l.val ∈ (ω : M) := by
      by_contra hlω
      exact hmin l.val (by simp [hlω, mem_iff.1 hl]) (h' ▸ mem_succ_self _)
    exact hmω (h' ▸ ω_succ_closed hlω)

omit [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Nonempty (Inner K)] [(Inner K)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
lemma isOrdinal_val_iff {x : Inner K} : IsOrdinal x.val ↔ IsOrdinal x :=
  (isOrdinal_iff IsTransClass.trans x).symm

/-- **The levels of the hierarchy are absolute.** -/
theorem val_level (B : Inner K) {α : Inner K} (hα : IsOrdinal α) :
    (level B α).val = level B.val α.val := by
  -- the function `β ↦ S(β)` on `α + 1`, computed in `K`
  obtain ⟨g, hg⟩ := replacement_exists (succ α) (fun β => ⟨β, level B β⟩ₖ) (by definability)
  have hg' : ∀ β y : M, ⟨β, y⟩ₖ ∈ g.val →
      ∃ γ ∈ succ α, β = γ.val ∧ y = (level B γ).val := fun β y h => by
    have hK := of_kpair (g.mem_of_mem_val h)
    obtain ⟨γ, hγ, h'⟩ := (hg ⟨⟨β, hK.1⟩, ⟨y, hK.2⟩⟩ₖ).1 (kpair_mem_iff'.2 h)
    obtain ⟨h₁, h₂⟩ := kpair_iff.1 h'
    exact ⟨γ, hγ, congrArg val h₁, congrArg val h₂⟩
  have hgmem : ∀ γ ∈ succ α, ⟨γ.val, (level B γ).val⟩ₖ ∈ g.val := fun γ hγ =>
    kpair_mem_iff'.1 ((hg _).2 ⟨γ, hγ, rfl⟩)
  have hαo : IsOrdinal (succ α) := IsOrdinal.succ
  -- it agrees with the function computed in `M`, by induction in `M`
  have key : ∀ β : Ordinal M, ∀ y, ⟨β.val, y⟩ₖ ∈ g.val → y = level B.val β.val := by
    apply transfinite_induction (P := fun β => ∀ y, ⟨β, y⟩ₖ ∈ g.val → y = level B.val β)
    · definability
    · intro β ih y hy
      obtain ⟨γ, hγ, hβγ, rfl⟩ := hg' _ _ hy
      have hγo : IsOrdinal γ := IsOrdinal.of_mem hγ
      have hstep : ∀ δ ∈ γ, (level B δ).val = level B.val δ.val := fun δ hδ =>
        ih ⟨δ.val, isOrdinal_val_iff.2 (IsOrdinal.of_mem hδ)⟩
          (by rw [Ordinal.lt_def, hβγ]; exact mem_iff.1 hδ) _
          (hgmem δ (hαo.transitive γ hγ δ hδ))
      rw [hβγ]
      refine val_eq_of (fun z => ?_) fun z hz => ?_
      · rw [mem_level_iff hγo, mem_level_iff (isOrdinal_val_iff.2 hγo), mem_iff]
        refine or_congr_right ⟨?_, ?_⟩
        · rintro ⟨δ, hδ, hz⟩
          exact ⟨δ.val, mem_iff.1 hδ, by simpa [hstep δ hδ] using mem_iff.1 hz⟩
        · rintro ⟨δ, hδ, hz⟩
          have hδ' : (⟨δ, γ.mem_of_mem_val hδ⟩ : Inner K) ∈ γ := mem_iff.2 hδ
          exact ⟨_, hδ', mem_iff.2 (by rwa [val_step, hstep _ hδ'])⟩
      · rcases (mem_level_iff (isOrdinal_val_iff.2 hγo)).1 hz with hz | ⟨δ, hδ, hz⟩
        · exact B.mem_of_mem_val hz
        · have hδ' : (⟨δ, γ.mem_of_mem_val hδ⟩ : Inner K) ∈ γ := mem_iff.2 hδ
          rw [← hstep _ hδ', ← val_step] at hz
          exact mem_of_mem_val _ hz
  exact key ⟨α.val, isOrdinal_val_iff.2 hα⟩ _ (hgmem α (mem_succ_self α))

/-- Transitive closures are absolute. -/
theorem val_transClosure (x : Inner K) :
    (TransitiveClosure.transClosure x).val = TransitiveClosure.transClosure x.val := by
  open TransitiveClosure in
  -- the iterated unions of `x`, computed in `K`
  have hdef : ℒₛₑₜ-function₁ (itersUnion (V := Inner K)).result ![x] := by
    change ℒₛₑₜ-relation (fun y n : Inner K => y = itersUnion.result ![x] n)
    simp only [NaturalNumberRec.Construction.result_graph]
    definability
  obtain ⟨g, hg⟩ := replacement_exists (ω : Inner K) (fun n => ⟨n, itersUnion.result ![x] n⟩ₖ)
    (by definability)
  have hgmem : ∀ n ∈ (ω : Inner K), ⟨n.val, (itersUnion.result ![x] n).val⟩ₖ ∈ g.val := fun n hn =>
    kpair_mem_iff'.1 ((hg _).2 ⟨n, hn, rfl⟩)
  have hg' : ∀ n ∈ (ω : Inner K), ∀ y, ⟨n.val, y⟩ₖ ∈ g.val →
      y = (itersUnion.result ![x] n).val := fun n _ y h => by
    have hK := of_kpair (g.mem_of_mem_val h)
    obtain ⟨m, -, h'⟩ := (hg ⟨n, ⟨y, hK.2⟩⟩ₖ).1 (kpair_mem_iff'.2 h)
    obtain ⟨rfl, h₂⟩ := kpair_iff.1 h'
    exact congrArg val h₂
  have hT : IsTransitive (transClosure x.val) := isTransitive_transClosure
  -- each of them is contained in the transitive closure computed in `M`, by induction in `M`
  have key : ∀ n ∈ (ω : M), ∀ y, ⟨n, y⟩ₖ ∈ g.val → y ⊆ transClosure x.val := by
    apply naturalNumber_induction
    · have : ℒₛₑₜ-predicate (fun y : M => y ⊆ transClosure x.val) := by
        have := Subset.definable (V := M)
        exact Language.DefinableRel.comp (P := (Subset : M → M → Prop))
          (Language.DefinableFunction.projection 0) (Language.DefinableFunction.const _)
      definability
    · intro y hy
      have h0 : (0 : Inner K).val = 0 := val_empty
      rw [hg' 0 zero_mem_ω y (h0 ▸ hy), itersUnion.result_zero]
      exact self_subset_transClosure
    · intro n hn ih y hy
      have hnK : n ∈ (ω : Inner K).val := by simpa using hn
      let n' : Inner K := ⟨n, mem_of_mem_val _ hnK⟩
      have hn' : n' ∈ (ω : Inner K) := mem_iff.2 hnK
      have := hg' (succ n') (ω_succ_closed hn') y (by simpa using hy)
      rw [this, itersUnion.result_succ ![x] hn']
      intro z hz
      obtain ⟨w, hw, hzw⟩ := mem_sUnion_iff.1 (by simpa [itersUnion] using hz)
      exact hT.transitive w (ih _ (hgmem n' hn') w hw) z hzw
  refine subset_antisymm (fun z hz => ?_)
    (transClosure_subset (subset_iff.1 self_subset_transClosure) ⟨fun y hy => ?_⟩)
  · obtain ⟨n, hn, hzn⟩ := mem_transClosure_iff.1
      (mem_iff.2 hz : (⟨z, mem_of_mem_val _ hz⟩ : Inner K) ∈ transClosure x)
    exact key n.val (by simpa using mem_iff.1 hn) _ (hgmem n hn) z (mem_iff.1 hzn)
  · exact subset_iff.1 (isTransitive_transClosure.transitive
      (⟨y, mem_of_mem_val _ hy⟩ : Inner K) (mem_iff.2 hy))

end Inner

/-! ### `L(D, ℝ)` is the least inner model -/

section least

variable {K : Set M} [hK : IsTransClass K]

/-- **Absoluteness of `L(D, ℝ)`.** A transitive class `K` that satisfies ZF and contains `D`, `R`
and all ordinals computes `L(D, R)` correctly. -/
theorem inLReal_inner_iff (hM : M ⊨ ZF) (hKZF : Inner K ⊨ ZF) (hord : ∀ α : M, IsOrdinal α → α ∈ K)
    (D R x : Inner K) : InLReal D R x ↔ InLReal D.val R.val x.val := by
  have : Nonempty M := ⟨D.val⟩
  have := ToFoundation.models_ZF hM
  have : Nonempty (Inner K) := ⟨D⟩
  have := ToFoundation.models_ZF hKZF
  have hB : (TransitiveClosure.transClosure ({D, R} : Inner K)).val =
      TransitiveClosure.transClosure ({D.val, R.val} : M) := by
    simp [Inner.val_transClosure]
  rw [inLReal_iff, inLReal_iff, ← hB]
  constructor
  · rintro ⟨α, hα, hx⟩
    exact ⟨α.val, Inner.isOrdinal_val_iff.2 hα, Inner.val_level _ hα ▸ Inner.mem_iff.1 hx⟩
  · rintro ⟨α, hα, hx⟩
    have hα' : IsOrdinal (⟨α, hord α hα⟩ : Inner K) := Inner.isOrdinal_val_iff.1 hα
    exact ⟨_, hα', Inner.mem_iff.2 (by rwa [Inner.val_level _ hα'])⟩

/-- **`L(D, ℝ)` is the least inner model containing `D` and `ℝ`**: every transitive class `K` that
satisfies ZF and contains `D`, `R` and all ordinals contains `L(D, R)`. -/
theorem InLReal.mem_of_transitive (hM : M ⊨ ZF) (hKZF : Inner K ⊨ ZF)
    (hord : ∀ α : M, IsOrdinal α → α ∈ K) {D R x : M} (hD : D ∈ K) (hR : R ∈ K)
    (hx : InLReal D R x) : x ∈ K := by
  have : Nonempty M := ⟨D⟩
  have := ToFoundation.models_ZF hM
  have : Nonempty (Inner K) := ⟨⟨D, hD⟩⟩
  have := ToFoundation.models_ZF hKZF
  have hB : (TransitiveClosure.transClosure ({⟨D, hD⟩, ⟨R, hR⟩} : Inner K)).val =
      TransitiveClosure.transClosure ({D, R} : M) := by
    simp [Inner.val_transClosure]
  obtain ⟨α, hα, hx⟩ := inLReal_iff.1 hx
  have hα' : IsOrdinal (⟨α, hord α hα⟩ : Inner K) := Inner.isOrdinal_val_iff.1 hα
  rw [← hB, ← Inner.val_level _ hα'] at hx
  exact Inner.mem_of_mem_val _ hx

end least

/-- **`L(D, ℝ)` satisfies `V = L(D, ℝ)`.** -/
theorem LReal.inLReal (hM : M ⊨ ZF) {D R : M} (hD : InLReal D R D) (hR : InLReal D R R)
    (x : LReal D R) : InLReal (⟨D, hD⟩ : LReal D R) ⟨R, hR⟩ x := by
  have : Nonempty M := ⟨D⟩
  have := ToFoundation.models_ZF hM
  have : IsTransClass {x : M | InLReal D R x} := ⟨InLReal.of_mem⟩
  exact (inLReal_inner_iff hM (LReal.models_ZF hM D R) (fun _ hα => inLReal_ordinal D R hα) _ _ x).2
    x.property

end ADPlus
