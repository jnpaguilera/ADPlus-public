import ADPlus.SuslinTree

/-!
# The wellfounded relation of the second case

Let `u = ⟨j, ⟨g, Z⟩⟩` be the data for coding relations on `lam` (`InCode u v ξ η`). A real `x` codes
the pair of the real `x₀` and the ordinal `ordOf u x₁`. Suppose that player I wins the game by the
strategy `s`. Then `¬ Ill u lam w` can be expressed by an existential real quantifier over a
countable intersection of sets in `K`, so the relation

`y Rel x  ⇔  y₀ = x₀`, the relation coded by `x₀` is wellfounded, and it contains
`(ordOf u y₁, ordOf u x₁)`

has the form required by the rank bound (`relation_form`).
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The ordinal coded by the real `a`: the first digit of its first coordinate is the level. -/
noncomputable def ordOf (u a : M) : M :=
  (kpair.π₁ ((kpair.π₂ (kpair.π₂ u)) ‘ ((nth (kpair.π₁ u) a 0) ‘ 0))) ‘ (nth (kpair.π₁ u) a 1)

instance ordOf.kdefinable {K : Set M} : KFun₂ K (ordOf : M → M → M) := by
  have h1 := one_kelem (K := K)
  unfold ordOf; kdefinability

instance ordOf.definable : ℒₛₑₜ-function₂[M] ordOf := KDef.definable (K := (∅ : Set M))
    inferInstance

/-- The step of the relation on codes. -/
def Step (u lam y x : M) : Prop := nth (kpair.π₁ u) y 0 = nth (kpair.π₁ u) x 0 ∧
    ¬ Ill u lam (nth (kpair.π₁ u) x 0) ∧
  InCode u (nth (kpair.π₁ u) x 0) (ordOf u (nth (kpair.π₁ u) y 1)) (ordOf u (nth (kpair.π₁ u) x 1))

instance Step.kdefinable {K : Set M} : KDef₄ K (Step : M → M → M → M → Prop) := by
  have h1 := one_kelem (K := K)
  unfold Step
  refine .and ?_ (.and ?_ ?_) <;> kdefinability

instance Step.definable : ℒₛₑₜ-relation₄[M] Step := KDef.definable (K := (∅ : Set M)) inferInstance

/-- The step relation has no infinite descending sequences of reals. -/
lemma step_wf {j g Z lam : M} (hDC : DCReal M)
    (hlam : ∀ v ∈ (ω : M) ^ (ω : M), ∀ ξ η, InCode ⟨j, ⟨g, Z⟩ₖ⟩ₖ v ξ η →
      ξ ∈ lam ∧ η ∈ lam) (hjn : ∀ x ∈ (ω : M) ^ (ω : M), nth j x 0 ∈ (ω : M) ^ (ω : M)) {Rel : M}
    (hRel : ∀ y x, ⟨y, x⟩ₖ ∈ Rel ↔ (y ∈ (ω : M) ^ (ω : M) ∧ x ∈ (ω : M) ^ (ω : M)) ∧
        Step ⟨j, ⟨g, Z⟩ₖ⟩ₖ lam y x) :
    WellFoundedOn ((ω : M) ^ (ω : M)) Rel := by
  intro S hS hne
  by_contra! hcon
  obtain ⟨E, hE⟩ := separation_exists (S ×ˢ S) (fun z => ⟨kpair.π₂ z, kpair.π₁ z⟩ₖ ∈ Rel)
      (by clear * -; definability)
  obtain ⟨f, hf, hfE⟩ := hDC.chain (isRealImage_reals.mono hS) E hne fun x hx => by
    obtain ⟨y, hy, hyx⟩ := hcon x hx
    exact ⟨y, hy, (hE _).2 ⟨kpair_mem_iff.2 ⟨hx, hy⟩, by simpa using hyx⟩⟩
  have hst : ∀ n ∈ (ω : M), Step ⟨j, ⟨g, Z⟩ₖ⟩ₖ lam (f ‘ (succ n)) (f ‘ n) := fun n hn => by
    have := ((hE _).1 (hfE n hn)).2
    simp only [kpair.π₁_kpair, kpair.π₂_kpair] at this
    exact ((hRel _ _).1 this).2
  have hfR : ∀ n ∈ (ω : M), f ‘ n ∈ (ω : M) ^ (ω : M) := fun n hn => hS _ (value_mem hf hn)
  simp only [Step, kpair.π₁_kpair] at hst
  -- the first coordinate is constant
  have hc : ∀ n ∈ (ω : M), nth j (f ‘ n) 0 = nth j (f ‘ 0) 0 := by
    apply naturalNumber_induction
    · clear * -; definability
    · rfl
    · intro n hn ih; rw [(hst n hn).1, ih]
  refine (hst 0 zero_mem_ω).2.1 ?_
  obtain ⟨G, hG, hGr⟩ := exists_graph (X := (ω : M)) (Y := lam)
      (fun n => ordOf ⟨j, ⟨g, Z⟩ₖ⟩ₖ (nth j (f ‘ n) 1))
    (by clear * -; definability) fun n hn => (hlam _ (hjn _ (hfR n hn)) _ _ (hst n hn).2.2).2
  have hGv : ∀ n ∈ (ω : M), G ‘ n = ordOf ⟨j, ⟨g, Z⟩ₖ⟩ₖ (nth j (f ‘ n) 1) := fun n hn =>
      value_eq hG ((hGr _ _).2 ⟨hn, rfl⟩)
  refine ⟨G, hG, fun n hn => ?_⟩
  rw [hGv _ (ω_succ_closed hn), hGv n hn, ← hc n hn]
  exact (hst n hn).2.2

/-- A real with a given first digit. -/
lemma exists_digit {n : M} (hn : n ∈ (ω : M)) : ∃ x ∈ (ω : M) ^ (ω : M), x ‘ 0 = n := by
  obtain ⟨x, hx, hxr⟩ := exists_graph (X := (ω : M)) (Y := (ω : M)) (fun _ => n) (by definability)
      fun _ _ => hn
  exact ⟨x, hx, value_eq hx ((hxr _ _).2 ⟨zero_mem_ω, rfl⟩)⟩

section
variable {j p g Z lam : M} (hj : IsCoding j) (hZ : IsLevels j p g Z) (hlam : IsOrdinal lam)
    (hg : g ∈ lam ^ (ω : M))
  (hcof : ∀ β ∈ lam, ∃ n ∈ (ω : M), β ∈ g ‘ n)
include hj hZ hlam hg hcof

omit hlam hg in
/-- Every ordinal below `lam` is coded by a real. -/
lemma exists_ordOf {ξ : M} (hξ : ξ ∈ lam) : ∃ a ∈ (ω : M) ^ (ω : M), ordOf ⟨j, ⟨g, Z⟩ₖ⟩ₖ a = ξ := by
  obtain ⟨n, hn, hξn⟩ := hcof ξ hξ
  obtain ⟨r, hr, hrξ⟩ := (hZ n hn).2.1.2 ξ (mem_succ_iff.2 (.inr hξn))
  obtain ⟨d, hd, hdn⟩ := exists_digit hn
  refine ⟨rpair j d r, rpair_mem hj hd hr, ?_⟩
  simp only [ordOf, kpair.π₁_kpair, kpair.π₂_kpair]
  rw [nth_rpair₀ hj hd hr, nth_rpair₁ hj hd hr, hdn, hrξ]

omit hj hZ hcof in
lemma InCode.mem_lam {v ξ η : M} (h : InCode ⟨j, ⟨g, Z⟩ₖ⟩ₖ v ξ η) : ξ ∈ lam ∧ η ∈ lam := by
  obtain ⟨n, hn, -⟩ := h
  simp only [kpair.π₁_kpair, kpair.π₂_kpair] at hn
  have hgn := value_mem hg hn.1
  have key : ∀ ξ ∈ succ (g ‘ n), ξ ∈ lam := fun ξ hξ => by
    rcases mem_succ_iff.1 hξ with rfl | hξ
    exacts [hgn, hlam.transitive _ hgn _ hξ]
  exact ⟨key _ hn.2.1.1, key _ hn.2.1.2⟩

/-- Every relation on `lam` without infinite descending sequences can be mapped into the step
relation. -/
theorem exists_node_map (hDC : DCReal M) {Rel : M}
    (hRel : ∀ y x, ⟨y, x⟩ₖ ∈ Rel ↔ (y ∈ (ω : M) ^ (ω : M) ∧ x ∈ (ω : M) ^ (ω : M)) ∧
        Step ⟨j, ⟨g, Z⟩ₖ⟩ₖ lam y x) :
    ∀ A ⊆ lam ×ˢ lam, (¬ ∃ f ∈ lam ^ (ω : M), ∀ n ∈ (ω : M), ⟨f ‘ (succ n), f ‘ n⟩ₖ ∈ A) →
      ∃ D : M, (∀ ξ ∈ lam, ∃ x ∈ (ω : M) ^ (ω : M), ⟨ξ, x⟩ₖ ∈ D) ∧ ∀ ξ ∈ lam, ∀ η ∈ lam,
          ⟨ξ, η⟩ₖ ∈ A →
        ∀ x ∈ (ω : M) ^ (ω : M), ∀ y ∈ (ω : M) ^ (ω : M), ⟨ξ, x⟩ₖ ∈ D → ⟨η, y⟩ₖ ∈ D →
            ⟨x, y⟩ₖ ∈ Rel := by
  intro A _ hwf
  obtain ⟨v, hv, hvA⟩ := exists_relation_code hDC hj hZ hlam hg hcof (A := A)
  obtain ⟨D, hD⟩ := separation_exists (lam ×ˢ ((ω : M) ^ (ω : M)))
      (fun z => nth j (kpair.π₂ z) 0 = v ∧
    ordOf ⟨j, ⟨g, Z⟩ₖ⟩ₖ (nth j (kpair.π₂ z) 1) = kpair.π₁ z) (by clear * -; definability)
  have hD' : ∀ ξ x, ⟨ξ, x⟩ₖ ∈ D ↔ (ξ ∈ lam ∧ x ∈ (ω : M) ^ (ω : M)) ∧ nth j x 0 = v ∧
      ordOf ⟨j, ⟨g, Z⟩ₖ⟩ₖ (nth j x 1) = ξ := fun ξ x => by
    rw [hD]; simp only [kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  have hill : ¬ Ill ⟨j, ⟨g, Z⟩ₖ⟩ₖ lam v := fun ⟨f, hf, hfs⟩ => hwf ⟨f, hf, fun n hn =>
    (hvA _ (value_mem hf (ω_succ_closed hn)) _ (value_mem hf hn)).1 (hfs n hn)⟩
  refine ⟨D, fun ξ hξ => ?_, fun ξ hξ η hη hA x hx y hy hxD hyD => ?_⟩
  · obtain ⟨a, ha, haξ⟩ := exists_ordOf hj hZ hcof hξ
    exact ⟨rpair j v a, rpair_mem hj hv ha, (hD' _ _).2 ⟨⟨hξ, rpair_mem hj hv ha⟩,
        nth_rpair₀ hj hv ha, by
      rw [nth_rpair₁ hj hv ha, haξ]⟩⟩
  · obtain ⟨-, hx₀, hx₁⟩ := (hD' _ _).1 hxD
    obtain ⟨-, hy₀, hy₁⟩ := (hD' _ _).1 hyD
    refine (hRel _ _).2 ⟨⟨hx, hy⟩, ?_⟩
    simp only [Step, kpair.π₁_kpair]
    rw [hx₀, hy₀, hx₁, hy₁]
    exact ⟨rfl, hill, (hvA ξ hξ η hη).2 hA⟩

end

/-! ### The form of the relation -/

/-- `x`, `y` and the witnesses are coordinates of one real `t`. -/
noncomputable def ty (j t : M) : M := nth j (nth j t 0) 0
noncomputable def tx (j t : M) : M := nth j (nth j t 0) 1
noncomputable def tz (j t : M) : M := nth j (nth j t 1) 0
noncomputable def th (j t : M) : M := nth j (nth j (nth j t 1) 1) 0
noncomputable def ta (j t : M) : M := nth j (nth j (nth j t 1) 1) 1

instance ty.kdefinable {K : Set M} : KFun₂ K (ty : M → M → M) := by unfold ty; kdefinability
instance tx.kdefinable {K : Set M} : KFun₂ K (tx : M → M → M) := by
  have h1 := one_kelem (K := K)
  unfold tx; kdefinability
instance tz.kdefinable {K : Set M} : KFun₂ K (tz : M → M → M) := by
  have h1 := one_kelem (K := K)
  unfold tz; kdefinability
instance th.kdefinable {K : Set M} : KFun₂ K (th : M → M → M) := by
  have h1 := one_kelem (K := K)
  have : KFun₂ K (fun j t : M => nth j (nth j t 1) 1) := by kdefinability
  unfold th; kdefinability
instance ta.kdefinable {K : Set M} : KFun₂ K (ta : M → M → M) := by
  have h1 := one_kelem (K := K)
  have : KFun₂ K (fun j t : M => nth j (nth j t 1) 1) := by kdefinability
  unfold ta; kdefinability

instance ty.definable : ℒₛₑₜ-function₂[M] ty := KDef.definable (K := (∅ : Set M)) inferInstance
instance tx.definable : ℒₛₑₜ-function₂[M] tx := KDef.definable (K := (∅ : Set M)) inferInstance
instance tz.definable : ℒₛₑₜ-function₂[M] tz := KDef.definable (K := (∅ : Set M)) inferInstance
instance th.definable : ℒₛₑₜ-function₂[M] th := KDef.definable (K := (∅ : Set M)) inferInstance
instance ta.definable : ℒₛₑₜ-function₂[M] ta := KDef.definable (K := (∅ : Set M)) inferInstance

/-- The level used by the code `y` of a node. -/
noncomputable def tagOf (j y : M) : M := (nth j (nth j y 1) 0) ‘ 0

instance tagOf.kdefinable {K : Set M} : KFun₂ K (tagOf : M → M → M) := by
  have h1 := one_kelem (K := K)
  have : KFun₂ K (fun j y : M => nth j (nth j y 1) 0) := by kdefinability
  unfold tagOf; kdefinability

instance tagOf.definable : ℒₛₑₜ-function₂[M] tagOf := KDef.definable (K := (∅ : Set M))
    inferInstance

/-- The part of the condition that does not depend on the index `n`. -/
def FixCond (j c s C : M) (E : M → M → M) (t : M) : Prop := nth j (ty j t) 0 = nth j (tx j t) 0 ∧
    tz j t ∈ C ∧
  nth j (LI c s (nth j (tx j t) 0)) 1 = E (th j t) (tz j t)

/-- The part that says that `th` is the value of `H`. -/
def GraphCond (j c s Γ n t : M) : Prop :=
  rpair j (rpair j (nth j (LI c s (nth j (tx j t) 0)) 0) (th j t)) (ta j t) ∈ Γ ‘ n

/-- The part that says that the coded relation holds, for nodes whose levels are coded by `n`. -/
def NodeCond (u n t : M) : Prop := jp (kpair.π₁ u) (tagOf (kpair.π₁ u) (ty (kpair.π₁ u) t))
    (tagOf (kpair.π₁ u) (tx (kpair.π₁ u) t)) = n →
  InCode u (nth (kpair.π₁ u) (tx (kpair.π₁ u) t) 0)
      (ordOf u (nth (kpair.π₁ u) (ty (kpair.π₁ u) t) 1))
    (ordOf u (nth (kpair.π₁ u) (tx (kpair.π₁ u) t) 1))

instance NodeCond.kdefinable {K : Set M} : KDef₃ K (NodeCond : M → M → M → Prop) := by
  have h1 := one_kelem (K := K)
  have h₁ : KFun₂ K (fun u t : M => ordOf u (nth (kpair.π₁ u) (ty (kpair.π₁ u) t) 1)) :=
      by kdefinability
  have h₂ : KFun₂ K (fun u t : M => ordOf u (nth (kpair.π₁ u) (tx (kpair.π₁ u) t) 1)) :=
      by kdefinability
  have h₃ : KFun₂ K (fun u t : M => nth (kpair.π₁ u) (tx (kpair.π₁ u) t) 0) := by kdefinability
  have h₄ : KFun₂ K (fun u t : M => jp (kpair.π₁ u) (tagOf (kpair.π₁ u) (ty (kpair.π₁ u) t))
    (tagOf (kpair.π₁ u) (tx (kpair.π₁ u) t))) := by kdefinability
  unfold NodeCond
  refine .imp ?_ ?_
  · kdefinability
  · kdefinability

instance NodeCond.definable : ℒₛₑₜ-relation₃[M] NodeCond := KDef.definable (K := (∅ : Set M))
    inferInstance

end ADPlus
