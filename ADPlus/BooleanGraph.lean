import ADPlus.SmallSets
import ADPlus.CodingLemma

/-!
# From graphs to official `∞`-Borel codes

An official `∞`-Borel code (`IsBorelCode`) is a wellfounded tree of finite sequences of ordinals. It
is easier to construct a wellfounded graph whose nodes may be shared.

* A *Boolean graph* (`IsBoolGraph`) has the same labels as an official code. Its tree of finite
  paths is an official code (`isInfBorel_of_boolGraph'`), for every wellorderable set of nodes.
* A *relational code* (`IsRelCode`) is more flexible. Each node stands for the union of its children
  and of the tests `x(n) = m` attached to it, and is complemented if it lies in a given set `N`. The
  set of reals at which a node is true is `∞`-Borel in the official sense (`isInfBorel_of_relCode`).

Both theorems take the truth sets of the graph as given.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A Boolean graph: `⟨t, s⟩ ∈ C` says that `t` is a child of `s`. -/
structure IsBoolGraph (Q C l : M) : Prop where
  rel : C ⊆ Q ×ˢ Q
  wf : WellFoundedOn Q C
  func : ∃ Y : M, l ∈ Y ^ Q
  node : ∀ s a, ⟨s, a⟩ₖ ∈ l → ((∃ n ∈ (ω : M), ∃ m ∈ (ω : M), a = ⟨n, m⟩ₖ) ∧ ∀ t, ⟨t, s⟩ₖ ∉ C) ∨
    (a = ∅ ∧ ∃ t, ⟨t, s⟩ₖ ∈ C ∧ ∀ t', ⟨t', s⟩ₖ ∈ C → t' = t) ∨ a = succ ∅

/-- `E` is the set of nodes that are true at `x`. -/
def IsGraphTruth (Q C l x E : M) : Prop :=
  E ⊆ Q ∧ ∀ s a, ⟨s, a⟩ₖ ∈ l →
    (∀ n ∈ (ω : M), ∀ m ∈ (ω : M), a = ⟨n, m⟩ₖ → (s ∈ E ↔ ⟨n, m⟩ₖ ∈ x)) ∧
    (a = ∅ → (s ∈ E ↔ ∃ t, ⟨t, s⟩ₖ ∈ C ∧ t ∉ E)) ∧
    (a = succ ∅ → (s ∈ E ↔ ∃ t, ⟨t, s⟩ₖ ∈ C ∧ t ∈ E))

/-- The tree of finite paths in the graph that start below `r`. -/
noncomputable def pathTree (C r γ : M) : M :=
  {p ∈ finSeq γ ; ∀ i ∈ domain p, ⟨p ‘ i, endNode r (p ↾ i)⟩ₖ ∈ C}

lemma mem_pathTree_iff {C r γ p : M} : p ∈ pathTree C r γ ↔
    p ∈ finSeq γ ∧ ∀ i ∈ domain p, ⟨p ‘ i, endNode r (p ↾ i)⟩ₖ ∈ C := by
  simp only [pathTree, mem_sep_iff]

lemma empty_mem_pathTree (C r γ : M) : (∅ : M) ∈ pathTree C r γ :=
  mem_pathTree_iff.2 ⟨empty_mem_finSeq γ, by simp⟩

lemma restrict_mem_pathTree {C r γ p n k : M} (hn : n ∈ (ω : M)) (hp : p ∈ γ ^ n)
    (h : p ∈ pathTree C r γ) (hk : k ∈ succ n) : p ↾ k ∈ pathTree C r γ := by
  have hno : IsOrdinal n := IsOrdinal.nat hn
  have hkn : k ⊆ n := by
    rcases mem_succ_iff.1 hk with rfl | hk
    · exact subset_refl _
    · exact hno.transitive _ hk
  have hkω : k ∈ (ω : M) := by
    rcases mem_succ_iff.1 hk with rfl | hk
    · exact hn
    · exact subset_omega_of_mem n hn k hk
  have hpk := restrict_mem_function' hp hkn
  have hko : IsOrdinal k := IsOrdinal.nat hkω
  refine mem_pathTree_iff.2 ⟨mem_finSeq_iff.2 ⟨k, hkω, hpk⟩, fun i hi => ?_⟩
  rw [domain_eq_of_mem_function hpk] at hi
  rw [value_restrict' hp hkn hi, restrict_restrict_of_subset (hko.transitive _ hi)]
  exact (mem_pathTree_iff.1 h).2 i (by rw [domain_eq_of_mem_function hp]; exact hkn i hi)

lemma append_mem_pathTree_iff {C r γ p n q : M} (hn : n ∈ (ω : M)) (hp : p ∈ γ ^ n)
    (h : p ∈ pathTree C r γ) (hq : q ∈ γ) :
    append p q ∈ pathTree C r γ ↔ ⟨q, endNode r p⟩ₖ ∈ C := by
  have ha := append_mem_function hp hq
  have hno : IsOrdinal n := IsOrdinal.nat hn
  rw [mem_pathTree_iff, domain_eq_of_mem_function ha]
  constructor
  · rintro ⟨-, h'⟩
    have := h' n (mem_succ_self n)
    rwa [append_value hp hq, append_restrict hp hq] at this
  · intro h'
    refine ⟨mem_finSeq_iff.2 ⟨_, ω_succ_closed hn, ha⟩, fun i hi => ?_⟩
    rcases mem_succ_iff.1 hi with rfl | hi
    · rwa [append_value hp hq, append_restrict hp hq]
    · have hsub : n ⊆ succ n := by simp
      rw [← value_restrict' ha hsub hi, ← restrict_restrict_of_subset (hno.transitive _ hi),
        append_restrict hp hq]
      exact (mem_pathTree_iff.1 h).2 i (by rwa [domain_eq_of_mem_function hp])

lemma endNode_mem {Q C r γ p : M} (hC : C ⊆ Q ×ˢ Q) (hr : r ∈ Q) (h : p ∈ pathTree C r γ) :
    endNode r p ∈ Q := by
  obtain ⟨hp, hpC⟩ := mem_pathTree_iff.1 h
  obtain ⟨n, hn, hp⟩ := mem_finSeq_iff.1 hp
  rcases zero_or_succ n hn with rfl | ⟨m, hm, rfl⟩
  · rw [endNode, domain_eq_of_mem_function hp, zero_def]; simpa using hr
  · have hd := domain_eq_of_mem_function hp
    have hne : succ m ≠ ∅ := fun h => not_mem_empty (h ▸ mem_succ_self m)
    rw [endNode, hd, ite_eq_right hne, sUnion_succ (IsOrdinal.nat hm)]
    exact (kpair_mem_iff.1 (hC _ (hpC m (by rw [hd]; exact mem_succ_self m)))).1

lemma isChild_pathTree_iff {Q C r γ p t : M} (hC : C ⊆ Q ×ˢ Q) (hQ : Q ⊆ γ)
    (h : p ∈ pathTree C r γ) :
    IsChild (pathTree C r γ) p t ↔ ∃ q, ⟨q, endNode r p⟩ₖ ∈ C ∧ t = append p q := by
  obtain ⟨n, hn, hp⟩ := mem_finSeq_iff.1 (mem_pathTree_iff.1 h).1
  rw [isChild_append_iff hp fun s hs => (mem_pathTree_iff.1 hs).1]
  constructor
  · rintro ⟨ht, q, hq, rfl⟩
    exact ⟨q, (append_mem_pathTree_iff hn hp h hq).1 ht, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    have hqγ := hQ q (kpair_mem_iff.1 (hC _ hq)).1
    exact ⟨(append_mem_pathTree_iff hn hp h hqγ).2 hq, q, hqγ, rfl⟩

lemma endNode_append' {C r γ p q : M} (h : p ∈ pathTree C r γ) (hq : q ∈ γ) :
    endNode r (append p q) = q := by
  obtain ⟨n, hn, hp⟩ := mem_finSeq_iff.1 (mem_pathTree_iff.1 h).1
  exact endNode_append hn hp hq

lemma pathTree_wf {Q C r γ : M} (hC : C ⊆ Q ×ˢ Q) (hwf : WellFoundedOn Q C)
    (hr : r ∈ Q) : IsWFTree (pathTree C r γ) := by
  intro D hD ⟨p₀, hp₀⟩
  -- the end nodes of the initial segments of members of `D`
  obtain ⟨S, hS⟩ := separation_exists Q (fun q => ∃ t ∈ pathTree C r γ, ∃ p ∈ D, t ⊆ p ∧
    q = endNode r t) (by clear * -; definability)
  obtain ⟨z, hz, hmin⟩ := hwf S (fun q hq => ((hS q).1 hq).1)
    ⟨_, (hS _).2 ⟨endNode_mem hC hr (hD p₀ hp₀), p₀, hD p₀ hp₀, p₀, hp₀, subset_refl _, rfl⟩⟩
  obtain ⟨-, t, ht, p, hp, htp, rfl⟩ := (hS z).1 hz
  -- by minimality, no member of `D` properly extends `t`
  have key : ∀ p ∈ D, t ⊆ p → t = p := fun p hp htp => by
    obtain ⟨n, hn, htn⟩ := mem_finSeq_iff.1 (mem_pathTree_iff.1 ht).1
    obtain ⟨m, hm, hpm⟩ := mem_finSeq_iff.1 (mem_pathTree_iff.1 (hD p hp)).1
    have hno : IsOrdinal n := IsOrdinal.nat hn
    have hmo : IsOrdinal m := IsOrdinal.nat hm
    have hnm : n ⊆ m := fun i hi =>
      (mem_of_mem_functions hpm (htp _ (kpair_value_mem htn hi))).1
    rcases IsOrdinal.subset_iff.1 hnm with rfl | hlt
    · exact function_eq_of_subset htn hpm htp
    · exfalso
      have hsm : succ n ⊆ m := fun i hi => by
        rcases mem_succ_iff.1 hi with rfl | hi
        · exact hlt
        · exact hnm i hi
      have hsm' : succ n ∈ succ m := by
        have : IsOrdinal (succ n) := hno.succ
        rcases IsOrdinal.subset_iff.1 hsm with h | h
        · exact mem_succ_iff.2 (.inl h)
        · exact mem_succ_iff.2 (.inr h)
      have ht' : p ↾ (succ n) = append t (p ‘ n) := by
        have h₁ := restrict_mem_function' hpm hsm
        have h₂ := restrict_mem_function' hpm hnm
        have h₃ : p ↾ n = t := (function_eq_of_subset htn h₂ fun q hq => by
          obtain ⟨i, hi, y, hy, rfl⟩ := mem_prod_iff.1 (subset_prod_of_mem_function htn q hq)
          exact kpair_mem_restrict_iff.2 ⟨htp _ hq, hi⟩).symm
        rw [← append_eq h₁, restrict_restrict_of_subset (by simp),
          value_restrict' hpm hsm (mem_succ_self n), h₃]
      have hT := restrict_mem_pathTree hm hpm (hD p hp) hsm'
      have hγ := value_mem hpm hlt
      rw [ht'] at hT
      have hc := (append_mem_pathTree_iff hn htn ht hγ).1 hT
      have he := endNode_append' ht hγ
      refine hmin (p ‘ n) ((hS _).2 ⟨(kpair_mem_iff.1 (hC _ hc)).1, _, hT, p, hp, ?_, he.symm⟩) hc
      rw [← ht']; exact restrict_subset _ _
  obtain rfl := key p hp htp
  exact ⟨t, hp, fun s hs hts => (key s hs hts).symm⟩

lemma isNegLabel_iff {l : M} : IsNegLabel l ↔ l = ∅ := isEmp_iff

lemma pathTree_isOrdTree {C r γ : M} (hγ : IsOrdinal γ) : IsOrdTree (pathTree C r γ) := by
  refine ⟨⟨γ, ω, isOrd_iff.2 hγ, isOmega_iff.2 rfl, fun s hs => ?_⟩,
    ⟨∅, empty_mem_pathTree C r γ⟩, fun s n k r' hs hsn hk hr' => ?_⟩
  · obtain ⟨n, hn, h⟩ := mem_finSeq_iff.1 (mem_pathTree_iff.1 hs).1
    exact ⟨n, hn, isFunc_iff.2 h⟩
  · obtain ⟨m, hm, h⟩ := mem_finSeq_iff.1 (mem_pathTree_iff.1 hs).1
    obtain rfl : n = m := (hasDom_iff.1 hsn).2.symm.trans (domain_eq_of_mem_function h)
    obtain rfl := isRestr_iff.1 hr'
    exact restrict_mem_pathTree hm h hs (mem_succ_iff.2 (.inr hk))

/-- The label of a path is the label of its end node. -/
lemma exists_pathLabel {Q C l r γ Y : M} (hC : C ⊆ Q ×ˢ Q) (hr : r ∈ Q) (hl : l ∈ Y ^ Q) :
    ∃ l' ∈ Y ^ pathTree C r γ,
      ∀ p a, ⟨p, a⟩ₖ ∈ l' ↔ p ∈ pathTree C r γ ∧ ⟨endNode r p, a⟩ₖ ∈ l := by
  obtain ⟨l', hl', h⟩ := exists_graph (X := pathTree C r γ) (Y := Y) (fun p => l ‘ (endNode r p))
    (by clear * -; definability) fun p hp => value_mem hl (endNode_mem hC hr hp)
  refine ⟨l', hl', fun p a => (h p a).trans (and_congr_right fun hp => ⟨?_, fun ha => ?_⟩)⟩
  · rintro rfl; exact kpair_value_mem hl (endNode_mem hC hr hp)
  · exact (value_eq hl ha).symm

/-- **Unravelling a Boolean graph.** Let the nodes of a Boolean graph be ordinals. Then the set of
reals at which a given node `r` is true has an official code. -/
theorem isInfBorel_of_boolGraph (hM : M ⊨ ZF) {γ Q C l r A : M} (hγ : IsOrdinal γ) (hQ : Q ⊆ γ)
    (hG : IsBoolGraph Q C l) (hr : r ∈ Q) (hA : A ⊆ (ω : M) ^ (ω : M))
    (h : ∀ x ∈ (ω : M) ^ (ω : M), ∃ E, IsGraphTruth Q C l x E ∧ (x ∈ A ↔ r ∈ E)) :
    IsInfBorel ((ω : M) ^ (ω : M)) A := by
  obtain ⟨hC, hwf, ⟨Y, hl⟩, hnode⟩ := hG
  obtain ⟨l', hl', hll⟩ := exists_pathLabel (γ := γ) hC hr hl
  have hch : ∀ p ∈ pathTree C r γ, ∀ t, IsChild (pathTree C r γ) p t ↔
      ∃ q, ⟨q, endNode r p⟩ₖ ∈ C ∧ t = append p q := fun p hp t => isChild_pathTree_iff hC hQ hp
  have hend : ∀ p ∈ pathTree C r γ, ∀ q, ⟨q, endNode r p⟩ₖ ∈ C → endNode r (append p q) = q :=
    fun p hp q hq => endNode_append' hp (hQ q (kpair_mem_iff.1 (hC _ hq)).1)
  have hT : IsBoolTree (pathTree C r γ) l' := by
    refine ⟨pathTree_isOrdTree hγ, pathTree_wf hC hwf hr, ⟨Y, isFunc_iff.2 hl'⟩,
      fun p a hp ha => ?_⟩
    rcases hnode _ _ ((hll p a).1 (app_iff.1 ha)).2 with
      ⟨⟨n, hn, m, hm, rfl⟩, h⟩ | ⟨rfl, t, ht, hu⟩ | rfl
    · refine .inl ⟨⟨n, m, isBasicLabel_iff.2 ⟨hn, hm, rfl⟩⟩, fun t ht => ?_⟩
      obtain ⟨q, hq, -⟩ := (hch p hp t).1 ht
      exact h q hq
    · refine .inr (.inl ⟨isNegLabel_iff.2 rfl, append p t, (hch p hp _).2 ⟨t, ht, rfl⟩,
        fun t' ht' => ?_⟩)
      obtain ⟨q, hq, rfl⟩ := (hch p hp _).1 ht'
      rw [hu q hq]
    · exact .inr (.inr (isUnionLabel_iff.2 rfl))
  -- the truth sets
  have hE : ∀ x E, IsGraphTruth Q C l x E → ∃ E', IsTruthSet (pathTree C r γ) l' x E' ∧
      (∅ ∈ E' ↔ r ∈ E) := fun x E ⟨hEQ, hE⟩ => by
    obtain ⟨E', hE'⟩ := separation_exists (pathTree C r γ) (fun p => endNode r p ∈ E)
      (by clear * -; definability)
    refine ⟨E', ⟨fun p hp => ((hE' p).1 hp).1, fun p a hp ha => ?_⟩, ?_⟩
    · obtain ⟨h₁, h₂, h₃⟩ := hE _ _ ((hll p a).1 (app_iff.1 ha)).2
      have hpE : p ∈ E' ↔ endNode r p ∈ E := (hE' p).trans (and_iff_right hp)
      have hqE : ∀ q, ⟨q, endNode r p⟩ₖ ∈ C → (append p q ∈ E' ↔ q ∈ E) := fun q hq => by
        rw [hE', hend p hp q hq]
        exact and_iff_right (isChild_iff.1 ((hch p hp _).2 ⟨q, hq, rfl⟩)).1
      refine ⟨fun n m hb => ?_, fun hneg => ?_, fun hun => ?_⟩
      · obtain ⟨hn, hm, rfl⟩ := isBasicLabel_iff.1 hb
        rw [mem_iff_mem, hpE, app_iff]; exact h₁ n hn m hm rfl
      · rw [mem_iff_mem, hpE, h₂ (isNegLabel_iff.1 hneg)]
        constructor
        · rintro ⟨q, hq, hqn⟩
          exact ⟨_, (hch p hp _).2 ⟨q, hq, rfl⟩, fun h => hqn ((hqE q hq).1 h)⟩
        · rintro ⟨t, ht, htn⟩
          obtain ⟨q, hq, rfl⟩ := (hch p hp _).1 ht
          exact ⟨q, hq, fun h => htn ((hqE q hq).2 h)⟩
      · rw [mem_iff_mem, hpE, h₃ (isUnionLabel_iff.1 hun)]
        constructor
        · rintro ⟨q, hq, hqn⟩
          exact ⟨_, (hch p hp _).2 ⟨q, hq, rfl⟩, (hqE q hq).2 hqn⟩
        · rintro ⟨t, ht, htn⟩
          obtain ⟨q, hq, rfl⟩ := (hch p hp _).1 ht
          exact ⟨q, hq, (hqE q hq).1 htn⟩
    · rw [hE', endNode_empty]; exact and_iff_right (empty_mem_pathTree C r γ)
  refine ⟨⟨pathTree C r γ, l'⟩ₖ, ⟨_, _, isOPair_iff.2 rfl, hT⟩, fun x => ?_⟩
  rw [mem_iff_mem, mem_iff_mem]
  constructor
  · intro hx
    obtain ⟨E, hEt, hxE⟩ := h x (hA x hx)
    obtain ⟨E', hE', h0⟩ := hE x E hEt
    exact ⟨hA x hx, _, _, E', ∅, isOPair_iff.2 rfl, hE', isEmp_iff.2 rfl, h0.2 (hxE.1 hx)⟩
  · rintro ⟨hx, T, l'', E'', z, hc, hE'', hz, hzE⟩
    obtain ⟨rfl, rfl⟩ := kpair_iff.1 (isOPair_iff.1 hc)
    obtain rfl := isEmp_iff.1 hz
    obtain ⟨E, hEt, hxE⟩ := h x hx
    obtain ⟨E', hE', h0⟩ := hE x E hEt
    obtain rfl := hE'.eq hM hT hE''
    exact hxE.2 (h0.1 hzE)

/-! ### Graphs with wellorderable sets of nodes -/

/-- **Unravelling a Boolean graph** with any wellorderable set of nodes. -/
theorem isInfBorel_of_boolGraph' (hM : M ⊨ ZF) {Q C l r A : M} (hQ : WO Q)
    (hG : IsBoolGraph Q C l) (hr : r ∈ Q) (hA : A ⊆ (ω : M) ^ (ω : M))
    (h : ∀ x ∈ (ω : M) ^ (ω : M), ∃ E, IsGraphTruth Q C l x E ∧ (x ∈ A ↔ r ∈ E)) :
    IsInfBorel ((ω : M) ^ (ω : M)) A := by
  obtain ⟨γ, hγ, i, hi⟩ := hQ
  obtain ⟨hC, hwf, ⟨Y, hl⟩, hnode⟩ := hG
  have hCQ : ∀ t s, ⟨t, s⟩ₖ ∈ C → t ∈ Q ∧ s ∈ Q := fun t s h => kpair_mem_iff.1 (hC _ h)
  have hlQ : ∀ s a, ⟨s, a⟩ₖ ∈ l → s ∈ Q ∧ a ∈ Y := fun s a h => mem_of_mem_functions hl h
  obtain ⟨Q', hQ'⟩ := separation_exists γ (fun ξ => ∃ s ∈ Q, ξ = i ‘ s) (by clear * -; definability)
  obtain ⟨C', hC'⟩ := separation_exists (γ ×ˢ γ) (fun p => ∃ t s, p = ⟨i ‘ t, i ‘ s⟩ₖ ∧ ⟨t, s⟩ₖ ∈ C)
    (by clear * -; definability)
  obtain ⟨l', hl'⟩ := separation_exists (γ ×ˢ Y) (fun p => ∃ s a, p = ⟨i ‘ s, a⟩ₖ ∧ ⟨s, a⟩ₖ ∈ l)
    (by clear * -; definability)
  have hQi : ∀ s ∈ Q, i ‘ s ∈ Q' := fun s hs => (hQ' _).2 ⟨(hi s hs).1, s, hs, rfl⟩
  have hCi : ∀ t ∈ Q, ∀ s ∈ Q, ⟨i ‘ t, i ‘ s⟩ₖ ∈ C' ↔ ⟨t, s⟩ₖ ∈ C := fun t ht s hs => by
    rw [hC', kpair_mem_iff]
    refine ⟨?_, fun h => ⟨⟨(hi t ht).1, (hi s hs).1⟩, t, s, rfl, h⟩⟩
    rintro ⟨-, t', s', h, h'⟩
    obtain ⟨h₁, h₂⟩ := kpair_iff.1 h
    obtain ⟨ht', hs'⟩ := hCQ _ _ h'
    rwa [(hi t ht).2 t' ht' h₁, (hi s hs).2 s' hs' h₂]
  have hli : ∀ s ∈ Q, ∀ a, ⟨i ‘ s, a⟩ₖ ∈ l' ↔ ⟨s, a⟩ₖ ∈ l := fun s hs a => by
    rw [hl', kpair_mem_iff]
    refine ⟨?_, fun h => ⟨⟨(hi s hs).1, (hlQ s a h).2⟩, s, a, rfl, h⟩⟩
    rintro ⟨-, s', a', h, h'⟩
    obtain ⟨h₁, rfl⟩ := kpair_iff.1 h
    rwa [(hi s hs).2 s' (hlQ _ _ h').1 h₁]
  have hC'Q : ∀ t' s', ⟨t', s'⟩ₖ ∈ C' →
      ∃ t ∈ Q, ∃ s ∈ Q, t' = i ‘ t ∧ s' = i ‘ s := fun t' s' h => by
    obtain ⟨-, t, s, h₁, h₂⟩ := (hC' _).1 h
    obtain ⟨ht, hs⟩ := hCQ _ _ h₂
    exact ⟨t, ht, s, hs, kpair_iff.1 h₁⟩
  have hl'Q : ∀ s' a, ⟨s', a⟩ₖ ∈ l' → ∃ s ∈ Q, s' = i ‘ s := fun s' a h => by
    obtain ⟨-, s, a', h₁, h₂⟩ := (hl' _).1 h
    exact ⟨s, (hlQ _ _ h₂).1, (kpair_iff.1 h₁).1⟩
  refine isInfBorel_of_boolGraph hM hγ (Q := Q') (C := C') (l := l') (r := i ‘ r)
    (fun ξ hξ => ((hQ' ξ).1 hξ).1) ⟨fun p hp => ?_, fun S hS hne => ?_, ⟨Y, ?_⟩, fun s' a ha => ?_⟩
    (hQi r hr) hA fun x hx => ?_
  · obtain ⟨-, t, s, rfl, h₂⟩ := (hC' _).1 hp
    obtain ⟨ht, hs⟩ := hCQ _ _ h₂
    exact kpair_mem_iff.2 ⟨hQi t ht, hQi s hs⟩
  · obtain ⟨S', hS'⟩ := separation_exists Q (fun s => i ‘ s ∈ S) (by clear * -; definability)
    have hex : ∃ s, s ∈ S' := by
      obtain ⟨ξ, hξ⟩ := hne
      obtain ⟨-, s, hs, rfl⟩ := (hQ' ξ).1 (hS ξ hξ)
      exact ⟨s, (hS' s).2 ⟨hs, hξ⟩⟩
    obtain ⟨z, hz, hmin⟩ := hwf S' (fun s hs => ((hS' s).1 hs).1) hex
    obtain ⟨hzQ, hzS⟩ := (hS' z).1 hz
    refine ⟨_, hzS, fun ξ hξ h' => ?_⟩
    obtain ⟨-, s, hs, rfl⟩ := (hQ' ξ).1 (hS ξ hξ)
    exact hmin s ((hS' s).2 ⟨hs, hξ⟩) ((hCi s hs z hzQ).1 h')
  · refine mem_function.intro (fun p hp => ?_) fun ξ hξ => ?_
    · obtain ⟨-, s, a, rfl, h⟩ := (hl' _).1 hp
      exact kpair_mem_iff.2 ⟨hQi s (hlQ _ _ h).1, (hlQ _ _ h).2⟩
    · obtain ⟨-, s, hs, rfl⟩ := (hQ' ξ).1 hξ
      exact ⟨l ‘ s, (hli s hs _).2 (kpair_value_mem hl hs), fun a ha =>
        (value_eq hl ((hli s hs a).1 ha)).symm⟩
  · obtain ⟨s, hs, rfl⟩ := hl'Q s' a ha
    rcases hnode s a ((hli s hs a).1 ha) with ⟨h₁, h₂⟩ | ⟨h₁, t, ht, hu⟩ | h₁
    · refine .inl ⟨h₁, fun t' ht' => ?_⟩
      obtain ⟨t, ht, s₁, -, rfl, -⟩ := hC'Q _ _ ht'
      exact h₂ t ((hCi t ht s hs).1 ht')
    · refine .inr (.inl ⟨h₁, i ‘ t, (hCi t (hCQ _ _ ht).1 s hs).2 ht, fun t' ht' => ?_⟩)
      obtain ⟨t₁, ht₁, s₁, -, rfl, -⟩ := hC'Q _ _ ht'
      rw [hu t₁ ((hCi t₁ ht₁ s hs).1 ht')]
    · exact .inr (.inr h₁)
  · obtain ⟨E, ⟨hEQ, hE⟩, hxE⟩ := h x hx
    obtain ⟨E', hE'⟩ := separation_exists Q' (fun ξ => ∃ s ∈ E, ξ = i ‘ s)
      (by clear * -; definability)
    have hEi : ∀ s ∈ Q, i ‘ s ∈ E' ↔ s ∈ E := fun s hs => by
      rw [hE']
      refine ⟨?_, fun h => ⟨hQi s hs, s, h, rfl⟩⟩
      rintro ⟨-, s', hs', h⟩
      rwa [(hi s hs).2 s' (hEQ s' hs') h]
    refine ⟨E', ⟨fun ξ hξ => ((hE' ξ).1 hξ).1, fun s' a ha => ?_⟩, hxE.trans (hEi r hr).symm⟩
    obtain ⟨s, hs, rfl⟩ := hl'Q s' a ha
    obtain ⟨h₁, h₂, h₃⟩ := hE s a ((hli s hs a).1 ha)
    rw [hEi s hs]
    refine ⟨h₁, fun h => (h₂ h).trans ⟨?_, ?_⟩, fun h => (h₃ h).trans ⟨?_, ?_⟩⟩
    · rintro ⟨t, ht, h⟩
      have htQ := (hCQ _ _ ht).1
      exact ⟨_, (hCi t htQ s hs).2 ht, fun h' => h ((hEi t htQ).1 h')⟩
    · rintro ⟨t', ht, h⟩
      obtain ⟨t, htQ, s₁, -, rfl, -⟩ := hC'Q _ _ ht
      exact ⟨t, (hCi t htQ s hs).1 ht, fun h' => h ((hEi t htQ).2 h')⟩
    · rintro ⟨t, ht, h⟩
      have htQ := (hCQ _ _ ht).1
      exact ⟨_, (hCi t htQ s hs).2 ht, (hEi t htQ).2 h⟩
    · rintro ⟨t', ht, h⟩
      obtain ⟨t, htQ, s₁, -, rfl, -⟩ := hC'Q _ _ ht
      exact ⟨t, (hCi t htQ s hs).1 ht, (hEi t htQ).1 h⟩

/-! ### Relational codes -/

/-- A relational code. `⟨t, s⟩ ∈ C`: `t` is a child of `s`. `⟨s, ⟨n, m⟩⟩ ∈ L`: the test `x(n) = m`
is attached to `s`. A node is the union of its children and its tests; the nodes in a set `N` are
complemented. -/
structure IsRelCode (Q C L : M) : Prop where
  rel : C ⊆ Q ×ˢ Q
  wf : WellFoundedOn Q C
  leaf : L ⊆ Q ×ˢ ((ω : M) ×ˢ (ω : M))

/-- Some child or some test of `s` is true. -/
def Reach (C L x E s : M) : Prop := (∃ t ∈ E, ⟨t, s⟩ₖ ∈ C) ∨ ∃ p ∈ x, ⟨s, p⟩ₖ ∈ L

instance reach_definable (C L x : M) : ℒₛₑₜ-relation (Reach C L x) := by unfold Reach; definability

/-- `E` is the set of nodes that are true at `x`. -/
def IsRelTruth (Q C N L x E : M) : Prop :=
  E ⊆ Q ∧ ∀ s ∈ Q, (s ∈ N → (s ∈ E ↔ ¬ Reach C L x E s)) ∧ (s ∉ N → (s ∈ E ↔ Reach C L x E s))

/-- The child relation of the Boolean graph of a relational code. -/
def TagCh (C L a b : M) : Prop :=
  (∃ c, a = ⟨1, c⟩ₖ ∧ b = ⟨0, c⟩ₖ) ∨
  (∃ t s p, a = ⟨0, ⟨t, p⟩ₖ⟩ₖ ∧ b = ⟨1, ⟨s, p⟩ₖ⟩ₖ ∧ ⟨t, s⟩ₖ ∈ C) ∨
  (∃ s p q, a = ⟨2, ⟨s, q⟩ₖ⟩ₖ ∧ b = ⟨1, ⟨s, p⟩ₖ⟩ₖ ∧ ⟨s, q⟩ₖ ∈ L)

lemma tagCh_definable (C L : M) : ℒₛₑₜ-relation (TagCh C L) := by
  unfold TagCh; refine .or ?_ (.or ?_ ?_) <;> definability

/-- The labels of the Boolean graph of a relational code. -/
def TagLab (N b c : M) : Prop :=
  (∃ s p, b = ⟨0, ⟨s, p⟩ₖ⟩ₖ ∧ ((s ∈ N ∧ c = ∅) ∨ (s ∉ N ∧ c = succ ∅))) ∨
  (∃ d, b = ⟨1, d⟩ₖ ∧ c = succ ∅) ∨ (∃ s p, b = ⟨2, ⟨s, p⟩ₖ⟩ₖ ∧ c = p)

lemma tagLab_definable (N : M) : ℒₛₑₜ-relation (TagLab N) := by
  unfold TagLab; refine .or ?_ (.or ?_ ?_) <;> definability

/-- The truth sets of the Boolean graph of a relational code. -/
def TagTr (C L x E b : M) : Prop :=
  (∃ s p, b = ⟨0, ⟨s, p⟩ₖ⟩ₖ ∧ s ∈ E) ∨ (∃ s p, b = ⟨1, ⟨s, p⟩ₖ⟩ₖ ∧ Reach C L x E s) ∨
  (∃ s p, b = ⟨2, ⟨s, p⟩ₖ⟩ₖ ∧ p ∈ x)

lemma tagTr_definable (C L x E : M) : ℒₛₑₜ-predicate (TagTr C L x E) := by
  have := reach_definable C L x
  unfold TagTr; refine .or ?_ (.or ?_ ?_) <;> definability

lemma ne01 : (0 : M) ≠ 1 := FFL.FirstOrder.SetTheory.zero_ne_one

lemma ne10 : (1 : M) ≠ 0 := FFL.FirstOrder.SetTheory.one_ne_zero

lemma ne12 : (1 : M) ≠ 2 := two_ne_one'.symm

lemma ne02 : (0 : M) ≠ 2 := two_ne_zero'.symm

lemma kpair_ne_empty' (a b : M) : (⟨a, b⟩ₖ : M) ≠ ∅ := fun h => by
  have : ({a} : M) ∈ (⟨a, b⟩ₖ : M) := by simp [kpair]
  rw [h] at this; exact not_mem_empty this

section
variable {C L N x E s p a c : M}
lemma tagCh_zero : TagCh C L a ⟨0, c⟩ₖ ↔ a = ⟨1, c⟩ₖ := by simp [TagCh, kpair_iff]

lemma tagCh_one : TagCh C L a ⟨1, ⟨s, p⟩ₖ⟩ₖ ↔ (∃ t, a = ⟨0, ⟨t, p⟩ₖ⟩ₖ ∧ ⟨t, s⟩ₖ ∈ C) ∨
    ∃ q, a = ⟨2, ⟨s, q⟩ₖ⟩ₖ ∧ ⟨s, q⟩ₖ ∈ L := by
  simp only [TagCh, kpair_iff, ne10, false_and, and_false, exists_false, false_or, true_and]
  constructor
  · rintro (⟨t, s', p', rfl, ⟨rfl, rfl⟩, h⟩ | ⟨s', p', q, rfl, ⟨rfl, rfl⟩, h⟩)
    · exact .inl ⟨t, rfl, h⟩
    · exact .inr ⟨q, rfl, h⟩
  · rintro (⟨t, rfl, h⟩ | ⟨q, rfl, h⟩)
    · exact .inl ⟨t, s, p, rfl, ⟨rfl, rfl⟩, h⟩
    · exact .inr ⟨s, p, q, rfl, ⟨rfl, rfl⟩, h⟩

lemma tagCh_two : ¬ TagCh C L a ⟨2, c⟩ₖ := by
  simp [TagCh, kpair_iff, two_ne_zero', two_ne_one']

lemma tagLab_zero : TagLab N ⟨0, ⟨s, p⟩ₖ⟩ₖ c ↔ (s ∈ N ∧ c = ∅) ∨ (s ∉ N ∧ c = succ ∅) := by
  simp [TagLab, kpair_iff, ne02]

lemma tagLab_one : TagLab N ⟨1, a⟩ₖ c ↔ c = succ ∅ := by simp [TagLab, kpair_iff, ne12]

lemma tagLab_two : TagLab N ⟨2, ⟨s, p⟩ₖ⟩ₖ c ↔ c = p := by
  simpa [TagLab, kpair_iff, two_ne_zero', two_ne_one'] using eq_comm

lemma tagTr_zero : TagTr C L x E ⟨0, ⟨s, p⟩ₖ⟩ₖ ↔ s ∈ E := by simp [TagTr, kpair_iff, ne02]

lemma tagTr_one : TagTr C L x E ⟨1, ⟨s, p⟩ₖ⟩ₖ ↔ Reach C L x E s := by simp [TagTr, kpair_iff, ne12]

lemma tagTr_two : TagTr C L x E ⟨2, ⟨s, p⟩ₖ⟩ₖ ↔ p ∈ x := by
  simp [TagTr, kpair_iff, two_ne_zero', two_ne_one']
end

/-- The nodes of the Boolean graph of a relational code: `⟨i, ⟨s, p⟩⟩` with `i < 3`. -/
noncomputable def tagSet (Q : M) : M :=
  {b ∈ (ω : M) ×ˢ (Q ×ˢ ((ω : M) ×ˢ (ω : M))) ; kpair.π₁ b = 0 ∨ kpair.π₁ b = 1 ∨ kpair.π₁ b = 2}

lemma mem_tagSet_iff {Q i c : M} : ⟨i, c⟩ₖ ∈ tagSet Q ↔ (i = 0 ∨ i = 1 ∨ i = 2) ∧
    c ∈ Q ×ˢ ((ω : M) ×ˢ (ω : M)) := by
  simp only [tagSet, mem_sep_iff, kpair.π₁_kpair, kpair_mem_iff (x := i)]
  constructor
  · rintro ⟨⟨-, hc⟩, h⟩; exact ⟨h, hc⟩
  · rintro ⟨rfl | rfl | rfl, hc⟩ <;> simp [hc]

lemma tagSet_cases {Q b : M} (hb : b ∈ tagSet Q) : ∃ s ∈ Q, ∃ p ∈ (ω : M) ×ˢ (ω : M),
    b = ⟨0, ⟨s, p⟩ₖ⟩ₖ ∨ b = ⟨1, ⟨s, p⟩ₖ⟩ₖ ∨ b = ⟨2, ⟨s, p⟩ₖ⟩ₖ := by
  obtain ⟨i, -, c, hc, rfl⟩ := mem_prod_iff.1 (mem_sep_iff.1 hb).1
  obtain ⟨h, -⟩ := mem_tagSet_iff.1 hb
  obtain ⟨s, hs, p, hp, rfl⟩ := mem_prod_iff.1 hc
  rcases h with rfl | rfl | rfl
  · exact ⟨s, hs, p, hp, .inl rfl⟩
  · exact ⟨s, hs, p, hp, .inr (.inl rfl)⟩
  · exact ⟨s, hs, p, hp, .inr (.inr rfl)⟩

lemma WO.tagSet {Q : M} (hQ : WO Q) : WO (tagSet Q) :=
  have hω : WO (ω : M) := .ordinal IsOrdinal.ω
  (hω.prod (hQ.prod (hω.prod hω))).mono fun _ hb => (mem_sep_iff.1 hb).1

lemma tag_wf {Q C L Ch : M} (hG : IsRelCode Q C L)
    (hCh : ∀ a b, ⟨a, b⟩ₖ ∈ Ch ↔ (a ∈ tagSet Q ∧ b ∈ tagSet Q) ∧ TagCh C L a b) :
    WellFoundedOn (tagSet Q) Ch := by
  intro S hS ⟨b₀, hb₀⟩
  by_cases h2 : ∃ c, ⟨2, c⟩ₖ ∈ S
  · obtain ⟨c, hc⟩ := h2
    exact ⟨_, hc, fun a _ h => tagCh_two ((hCh _ _).1 h).2⟩
  · obtain ⟨S', hS'⟩ := separation_exists Q (fun s => ∃ p, ⟨0, ⟨s, p⟩ₖ⟩ₖ ∈ S ∨ ⟨1, ⟨s, p⟩ₖ⟩ₖ ∈ S)
      (by clear * -; definability)
    have hex : ∃ s, s ∈ S' := by
      obtain ⟨s, hs, p, -, rfl | rfl | rfl⟩ := tagSet_cases (hS b₀ hb₀)
      · exact ⟨s, (hS' s).2 ⟨hs, p, .inl hb₀⟩⟩
      · exact ⟨s, (hS' s).2 ⟨hs, p, .inr hb₀⟩⟩
      · exact absurd ⟨_, hb₀⟩ h2
    obtain ⟨s, hs, hmin⟩ := hG.wf S' (fun s hs => ((hS' s).1 hs).1) hex
    obtain ⟨hsQ, p, hp⟩ := (hS' s).1 hs
    by_cases h1 : ⟨1, ⟨s, p⟩ₖ⟩ₖ ∈ S
    · refine ⟨_, h1, fun a ha h => ?_⟩
      rcases tagCh_one.1 ((hCh _ _).1 h).2 with ⟨t, rfl, ht⟩ | ⟨q, rfl, -⟩
      · exact hmin t ((hS' t).2 ⟨(kpair_mem_iff.1 (hG.rel _ ht)).1, p, .inl ha⟩) ht
      · exact h2 ⟨_, ha⟩
    · refine ⟨_, hp.resolve_right h1, fun a ha h => ?_⟩
      rw [tagCh_zero.1 ((hCh _ _).1 h).2] at ha
      exact h1 ha

/-- **Relational codes give official codes.** -/
theorem isInfBorel_of_relCode (hM : M ⊨ ZF) {Q C N L r A : M} (hQ : WO Q)
    (hG : IsRelCode Q C L) (hr : r ∈ Q) (hA : A ⊆ (ω : M) ^ (ω : M))
    (h : ∀ x ∈ (ω : M) ^ (ω : M), ∃ E, IsRelTruth Q C N L x E ∧ (x ∈ A ↔ r ∈ E)) :
    IsInfBorel ((ω : M) ^ (ω : M)) A := by
  have hd₁ := tagCh_definable C L
  have hd₂ := tagLab_definable N
  obtain ⟨Ch, hCh⟩ := separation_exists (tagSet Q ×ˢ tagSet Q)
    (fun p => TagCh C L (kpair.π₁ p) (kpair.π₂ p)) (by clear * - hd₁; definability)
  have hCh' : ∀ a b, ⟨a, b⟩ₖ ∈ Ch ↔ (a ∈ tagSet Q ∧ b ∈ tagSet Q) ∧ TagCh C L a b := fun a b => by
    rw [hCh, kpair_mem_iff]; simp
  let Y : M := insert ∅ (insert (succ ∅) ((ω : M) ×ˢ (ω : M)))
  obtain ⟨l, hl⟩ := separation_exists (tagSet Q ×ˢ Y)
    (fun p => TagLab N (kpair.π₁ p) (kpair.π₂ p)) (by clear * - hd₂; definability)
  have hl' : ∀ a b, ⟨a, b⟩ₖ ∈ l ↔ (a ∈ tagSet Q ∧ b ∈ Y) ∧ TagLab N a b := fun a b => by
    rw [hl, kpair_mem_iff]; simp
  have hY0 : (∅ : M) ∈ Y := by simp [Y]
  have hY1 : (succ ∅ : M) ∈ Y := by simp [Y]
  have hY2 : ∀ p ∈ (ω : M) ×ˢ (ω : M), p ∈ Y := fun p hp => by
    simp only [Y, mem_insert]; exact .inr (.inr hp)
  have hn : ∀ i s p, (i = 0 ∨ i = 1 ∨ i = 2) → s ∈ Q → p ∈ (ω : M) ×ˢ (ω : M) →
      ⟨i, ⟨s, p⟩ₖ⟩ₖ ∈ tagSet Q := fun i s p hi hs hp =>
    mem_tagSet_iff.2 ⟨hi, kpair_mem_iff.2 ⟨hs, hp⟩⟩
  have h00 : (⟨∅, ∅⟩ₖ : M) ∈ (ω : M) ×ˢ (ω : M) := by simp
  have h1e : (succ ∅ : M) ≠ ∅ := fun h => not_mem_empty (h ▸ mem_succ_self (∅ : M))
  have hlab : ∀ n ∈ (ω : M), ∀ m ∈ (ω : M), (⟨n, m⟩ₖ : M) ≠ succ ∅ := fun n hn m hm h =>
    not_isUnionLabel_of_isBasicLabel (isBasicLabel_iff.2 ⟨hn, hm, rfl⟩) (isUnionLabel_iff.2 h)
  refine isInfBorel_of_boolGraph' hM (Q := tagSet Q) (C := Ch) (l := l)
    (r := ⟨0, ⟨r, ⟨∅, ∅⟩ₖ⟩ₖ⟩ₖ) hQ.tagSet ⟨fun p hp => ((hCh p).1 hp).1, tag_wf hG hCh', ⟨Y, ?_⟩, ?_⟩
    (hn _ _ _ (.inl rfl) hr h00) hA fun x hx => ?_
  · refine mem_function.intro (fun p hp => ((hl p).1 hp).1) fun b hb => ?_
    obtain ⟨s, hs, p, hp, rfl | rfl | rfl⟩ := tagSet_cases hb
    · by_cases hsN : s ∈ N
      · exact ⟨∅, (hl' _ _).2 ⟨⟨hb, hY0⟩, tagLab_zero.2 (.inl ⟨hsN, rfl⟩)⟩, fun c hc => by
          simpa [tagLab_zero, hsN] using ((hl' _ _).1 hc).2⟩
      · exact ⟨succ ∅, (hl' _ _).2 ⟨⟨hb, hY1⟩, tagLab_zero.2 (.inr ⟨hsN, rfl⟩)⟩, fun c hc => by
          simpa [tagLab_zero, hsN] using ((hl' _ _).1 hc).2⟩
    · exact ⟨succ ∅, (hl' _ _).2 ⟨⟨hb, hY1⟩, tagLab_one.2 rfl⟩, fun c hc =>
        tagLab_one.1 ((hl' _ _).1 hc).2⟩
    · exact ⟨p, (hl' _ _).2 ⟨⟨hb, hY2 p hp⟩, tagLab_two.2 rfl⟩, fun c hc =>
        tagLab_two.1 ((hl' _ _).1 hc).2⟩
  · intro b a hba
    obtain ⟨⟨hb, -⟩, hba⟩ := (hl' _ _).1 hba
    obtain ⟨s, hs, p, hp, rfl | rfl | rfl⟩ := tagSet_cases hb
    · rcases tagLab_zero.1 hba with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · refine .inr (.inl ⟨rfl, ⟨1, ⟨s, p⟩ₖ⟩ₖ, (hCh' _ _).2 ⟨⟨hn _ _ _ (.inr (.inl rfl)) hs hp, hb⟩,
          tagCh_zero.2 rfl⟩, fun t ht => tagCh_zero.1 ((hCh' _ _).1 ht).2⟩)
      · exact .inr (.inr rfl)
    · exact .inr (.inr (tagLab_one.1 hba))
    · obtain ⟨n, hn, m, hm, rfl⟩ := mem_prod_iff.1 hp
      exact .inl ⟨⟨n, hn, m, hm, tagLab_two.1 hba⟩, fun t ht => tagCh_two ((hCh' _ _).1 ht).2⟩
  · obtain ⟨E, ⟨hEQ, hE⟩, hxE⟩ := h x hx
    have hd₃ := tagTr_definable C L x E
    obtain ⟨E', hE'⟩ := separation_exists (tagSet Q) (TagTr C L x E) hd₃
    refine ⟨E', ⟨fun p hp => ((hE' p).1 hp).1, fun b a hba => ?_⟩, ?_⟩
    swap
    · rw [hE', tagTr_zero, hxE]; exact (and_iff_right (hn _ _ _ (.inl rfl) hr h00)).symm
    obtain ⟨⟨hb, -⟩, hba⟩ := (hl' _ _).1 hba
    rw [hE' b, and_iff_right hb]
    obtain ⟨s, hs, p, hp, rfl | rfl | rfl⟩ := tagSet_cases hb
    · have hb' := hn 1 s p (.inr (.inl rfl)) hs hp
      have hch : ∀ t, ⟨t, ⟨0, ⟨s, p⟩ₖ⟩ₖ⟩ₖ ∈ Ch ↔ t = ⟨1, ⟨s, p⟩ₖ⟩ₖ := fun t => by
        rw [hCh', tagCh_zero]
        exact ⟨fun h => h.2, fun h => ⟨⟨h ▸ hb', hb⟩, h⟩⟩
      have h1E : ⟨1, ⟨s, p⟩ₖ⟩ₖ ∈ E' ↔ Reach C L x E s := by
        rw [hE', tagTr_one]; exact and_iff_right hb'
      simp only [hch, tagTr_zero, exists_eq_left, h1E]
      rcases tagLab_zero.1 hba with ⟨hsN, rfl⟩ | ⟨hsN, rfl⟩
      · exact ⟨fun n _ m _ h => absurd h.symm (kpair_ne_empty' n m), fun _ => (hE s hs).1 hsN,
          fun h => absurd h.symm h1e⟩
      · exact ⟨fun n hn m hm h => absurd h.symm (hlab n hn m hm), fun h => absurd h h1e,
          fun _ => (hE s hs).2 hsN⟩
    · obtain rfl := tagLab_one.1 hba
      refine ⟨fun n hn m hm h => absurd h.symm (hlab n hn m hm), fun h => absurd h h1e, fun _ => ?_⟩
      rw [tagTr_one]
      simp only [hCh', tagCh_one, hE']
      constructor
      · rintro (⟨t, ht, hts⟩ | ⟨q, hq, hqL⟩)
        · have := hn 0 t p (.inl rfl) (hEQ t ht) hp
          exact ⟨_, ⟨⟨this, hb⟩, .inl ⟨t, rfl, hts⟩⟩, this, tagTr_zero.2 ht⟩
        · have := hn 2 s q (.inr (.inr rfl)) hs (kpair_mem_iff.1 (hG.leaf _ hqL)).2
          exact ⟨_, ⟨⟨this, hb⟩, .inr ⟨q, rfl, hqL⟩⟩, this, tagTr_two.2 hq⟩
      · rintro ⟨_, ⟨-, ⟨t, rfl, hts⟩ | ⟨q, rfl, hqL⟩⟩, -, h⟩
        · exact .inl ⟨t, tagTr_zero.1 h, hts⟩
        · exact .inr ⟨q, tagTr_two.1 h, hqL⟩
    · obtain rfl := tagLab_two.1 hba
      rw [tagTr_two]
      obtain ⟨n, hn, m, hm, rfl⟩ := mem_prod_iff.1 hp
      exact ⟨fun n' _ m' _ h => by rw [h], fun h => absurd h (kpair_ne_empty' n m),
        fun h => absurd h (hlab n hn m hm)⟩

end ADPlus
