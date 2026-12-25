import ADPlus.CodedFamilies

/-!
# Pruning an `∞`-Borel code

Let `B` have an official `∞`-Borel code, and let `θ > 0` be an ordinal. Either `B` has a relational
code whose nodes have an injection into `θ^{<ω}`, or there is such a code for a sequence of `θ` sets
of reals none of which is contained in the union of the earlier ones (`small_dichotomy`).

At each union node of the code, discard the children whose set is contained in the union of the
sets of the earlier children. This does not change the value of any remaining node
(`IsPrunedCode.truth`). A node is then described by the positions, among their remaining siblings,
of the nodes on the path leading to it (`exists_posInjection`). If all positions are below `θ`, the
first case holds. Otherwise take a maximal node with a child in a position at least `θ`; its first
`θ` children give the second case.

Everything is defined from the one given code, so that no choice is used. Compare Larson,
*Extensions of the Axiom of Determinacy*, Section 8.2.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Pruning -/

lemma isTruthSet_iff {T l x E : M} : IsTruthSet T l x E ↔ E ⊆ T ∧ ∀ s ∈ T, ∀ a, ⟨s, a⟩ₖ ∈ l →
    (∀ n ∈ (ω : M), ∀ m ∈ (ω : M), a = ⟨n, m⟩ₖ → (s ∈ E ↔ ⟨n, m⟩ₖ ∈ x)) ∧
    (a = ∅ → (s ∈ E ↔ ∃ t, IsChild T s t ∧ t ∉ E)) ∧
    (a = succ ∅ → (s ∈ E ↔ ∃ t, IsChild T s t ∧ t ∈ E)) := by
  simp only [IsTruthSet, isNegLabel_iff, isUnionLabel_iff, app_iff, isBasicLabel_iff, mem_iff_mem,
    sub_iff]
  refine and_congr_right fun _ => forall_congr' fun s => ⟨fun h hs a ha => ?_, fun h a hs ha => ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := h a hs ha
    exact ⟨fun n hn m hm e => h₁ n m ⟨hn, hm, e⟩, h₂, h₃⟩
  · obtain ⟨h₁, h₂, h₃⟩ := h hs a ha
    exact ⟨fun n m ⟨hn, hm, e⟩ => h₁ n hn m hm e, h₂, h₃⟩

/-- The clause for the node `s` with label `a`. -/
def TruthClause (T x E s a : M) : Prop :=
  (∀ n ∈ (ω : M), ∀ m ∈ (ω : M), a = ⟨n, m⟩ₖ → (s ∈ E ↔ ⟨n, m⟩ₖ ∈ x)) ∧
    (a = ∅ → (s ∈ E ↔ ∃ t, IsChild T s t ∧ t ∉ E)) ∧
    (a = succ ∅ → (s ∈ E ↔ ∃ t, IsChild T s t ∧ t ∈ E))

lemma truthClause_definable (T : M) : ℒₛₑₜ-relation₄ (TruthClause T) := by
  unfold TruthClause
  refine .and ?_ (.and ?_ ?_) <;> definability

lemma isTruthSet_definable (T l : M) : ℒₛₑₜ-relation (IsTruthSet T l) := by
  have h := truthClause_definable T
  have : ℒₛₑₜ-relation (fun x E : M =>
      E ⊆ T ∧ ∀ s ∈ T, ∀ a, ⟨s, a⟩ₖ ∈ l → TruthClause T x E s a) := by
    definability
  exact this.of_iff fun v => isTruthSet_iff

/-- `V` is the evaluation relation of the tree: `⟨s, x⟩ ∈ V` if the node `s` is true at `x`. -/
def IsEval (T l V : M) : Prop := ∀ x ∈ (ω : M) ^ (ω : M), ∃ E, IsTruthSet T l x E ∧
  ∀ s, ⟨s, x⟩ₖ ∈ V ↔ s ∈ E

lemma exists_isEval (hM : M ⊨ ZF) {T l : M} (hT : IsBoolTree T l) : ∃ V : M, IsEval T l V := by
  have hd := isTruthSet_definable T l
  obtain ⟨V, hV⟩ := separation_exists (T ×ˢ ((ω : M) ^ (ω : M))) (fun p =>
    ∃ E, IsTruthSet T l (kpair.π₂ p) E ∧ kpair.π₁ p ∈ E) (by clear * - hd; definability)
  refine ⟨V, fun x hx => ?_⟩
  obtain ⟨E, hE⟩ := exists_truthSet hT x
  refine ⟨E, hE, fun s => ?_⟩
  rw [hV, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  exact ⟨fun ⟨_, E', hE', h⟩ => hE'.eq hM hT hE ▸ h, fun h => ⟨⟨hE.1 s h, hx⟩, E, hE, h⟩⟩

/-- `t'` is a sibling of `t` with a smaller last entry -/
def Older (T t' t : M) : Prop := ∃ p, IsChild T p t' ∧ IsChild T p t ∧ endNode ∅ t' ∈ endNode ∅ t

instance older_definable : ℒₛₑₜ-relation₃[M] Older := by unfold Older; definability

/-- A child of a union node is irredundant if some real belongs to its set but not to the sets of
its older siblings. -/
def Irr (T l V t : M) : Prop := ∀ p, IsChild T p t → ⟨p, succ ∅⟩ₖ ∈ l →
  ∃ x ∈ (ω : M) ^ (ω : M), ⟨t, x⟩ₖ ∈ V ∧ ∀ t', Older T t' t → ⟨t', x⟩ₖ ∉ V

lemma irr_definable (T l V : M) : ℒₛₑₜ-predicate (Irr T l V) := by unfold Irr; definability

/-- The pruned tree. -/
def IsPruned (T l V T' : M) : Prop :=
  ∀ s, s ∈ T' ↔ s ∈ T ∧ ∀ k ∈ domain s, Irr T l V (s ↾ (succ k))

lemma exists_isPruned (T l V : M) : ∃ T' : M, IsPruned T l V T' := by
  have hd := irr_definable T l V
  exact separation_exists _ _ (by definability)

lemma IsPruned.restrict {T l V T' γ s k : M} (hT : T ⊆ finSeq γ)
    (hTr : ∀ s ∈ T, ∀ k ∈ succ (domain s), s ↾ k ∈ T) (hT' : IsPruned T l V T')
    (hs : s ∈ T') (hk : k ∈ succ (domain s)) : s ↾ k ∈ T' := by
  obtain ⟨hsT, h⟩ := (hT' s).1 hs
  obtain ⟨hn, hs'⟩ := mem_finSeq_iff'.1 (hT s hsT)
  have hno : IsOrdinal (domain s) := IsOrdinal.nat hn
  have hks : k ⊆ domain s := by
    rcases mem_succ_iff.1 hk with rfl | hk
    · exact subset_refl _
    · exact hno.transitive _ hk
  have hko : IsOrdinal k := by have := hno.succ; exact IsOrdinal.of_mem hk
  refine (hT' _).2 ⟨hTr s hsT k hk, fun i hi => ?_⟩
  rw [domain_eq_of_mem_function (restrict_mem_function' hs' hks)] at hi
  have hik : succ i ⊆ k := fun a ha => by
    rcases mem_succ_iff.1 ha with rfl | ha
    · exact hi
    · exact hko.transitive _ hi _ ha
  rw [restrict_restrict_of_subset hik]
  exact h i (hks i hi)

lemma IsPruned.child_iff {T l V T' γ s t : M} (hT : T ⊆ finSeq γ) (hT' : IsPruned T l V T')
    (hs : s ∈ T') (hst : IsChild T s t) : t ∈ T' ↔ Irr T l V t := by
  obtain ⟨hsT, h⟩ := (hT' s).1 hs
  obtain ⟨hn, hs'⟩ := mem_finSeq_iff'.1 (hT s hsT)
  obtain ⟨htT, y, hy, rfl⟩ := (isChild_append_iff hs' hT).1 hst
  have ha := append_mem_function hs' hy
  have haf : IsFunction (append s y) := IsFunction.of_mem ha
  have hself : (append s y) ↾ (succ (domain s)) = append s y :=
    IsFunction.restrict_eq_self _ _ (by rw [domain_eq_of_mem_function ha])
  rw [hT' (append s y), domain_eq_of_mem_function ha]
  constructor
  · rintro ⟨-, h'⟩
    have := h' _ (mem_succ_self _)
    rwa [hself] at this
  · intro h'
    refine ⟨htT, fun k hk => ?_⟩
    rcases mem_succ_iff.1 hk with rfl | hk
    · rwa [hself]
    · have hno : IsOrdinal (domain s) := IsOrdinal.nat hn
      have hks : succ k ⊆ domain s := fun a ha => by
        rcases mem_succ_iff.1 ha with rfl | ha
        · exact hk
        · exact hno.transitive _ hk _ ha
      rw [← restrict_restrict_of_subset hks, append_restrict hs' hy]
      exact h k hk

/-- The relational code given by the pruned tree. -/
structure IsPrunedCode (T l T' C N L : M) : Prop where
  child : ∀ t s, ⟨t, s⟩ₖ ∈ C ↔ (t ∈ T' ∧ s ∈ T') ∧ IsChild T s t
  neg : ∀ s, s ∈ N ↔ s ∈ T' ∧ ⟨s, ∅⟩ₖ ∈ l
  leaf : ∀ s p, ⟨s, p⟩ₖ ∈ L ↔ (s ∈ T' ∧ p ∈ (ω : M) ×ˢ (ω : M)) ∧ ⟨s, p⟩ₖ ∈ l
  isCode : IsRelCode T' C L

lemma exists_prunedCode {T l T' : M} (hwf : IsWFTree T) (hT' : T' ⊆ T) :
    ∃ C N L : M, IsPrunedCode T l T' C N L := by
  obtain ⟨C, hC⟩ := separation_exists (T' ×ˢ T') (fun p => IsChild T (kpair.π₂ p) (kpair.π₁ p))
    (by clear * -; definability)
  obtain ⟨N, hN⟩ := separation_exists T' (fun s => ⟨s, ∅⟩ₖ ∈ l) (by clear * -; definability)
  have hC' : ∀ t s, ⟨t, s⟩ₖ ∈ C ↔ (t ∈ T' ∧ s ∈ T') ∧ IsChild T s t := fun t s => by
    rw [hC, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  refine ⟨C, N, l ∩ (T' ×ˢ ((ω : M) ×ˢ (ω : M))), hC', hN, fun s p => ?_,
    fun p hp => ((hC p).1 hp).1, fun S hS hne => ?_, fun p hp => (mem_inter_iff.1 hp).2⟩
  · rw [mem_inter_iff, kpair_mem_iff, and_comm]
  · obtain ⟨s, hs, h⟩ := child_wf hwf (fun s hs => hT' s (hS s hs)) hne
    exact ⟨s, hs, fun t ht hts => h t ht ((hC' t s).1 hts).2⟩

lemma parent_unique {T p p' t : M} (h : IsChild T p t) (h' : IsChild T p' t) : p = p' := by
  obtain ⟨-, -, -, hd, hr⟩ := isChild_iff.1 h
  obtain ⟨-, -, -, hd', hr'⟩ := isChild_iff.1 h'
  rw [hr, hr', succ_inj.1 (hd.symm.trans hd')]

/-- **Pruning does not change truth**: the nodes of the pruned tree that are true at `x` form a
truth set for the pruned tree. -/
theorem IsPrunedCode.truth {T l V T' C N L γ x E : M} (hγ : IsOrdinal γ) (hBT : IsBoolTree T l)
    (hT : T ⊆ finSeq γ) (hT' : IsPruned T l V T')
    (hI : IsPrunedCode T l T' C N L) (hx : x ∈ (ω : M) ^ (ω : M)) (hE : IsTruthSet T l x E)
    (hV : ∀ s, ⟨s, x⟩ₖ ∈ V ↔ s ∈ E) : IsRelTruth T' C N L x (E ∩ T') := by
  obtain ⟨-, -, ⟨Y, hl⟩, hnode⟩ := hBT
  have hl' := isFunc_iff.1 hl
  have hlf : IsFunction l := IsFunction.of_mem hl'
  refine ⟨fun s hs => (mem_inter_iff.1 hs).2, fun s hs => ?_⟩
  have hsT := ((hT' s).1 hs).1
  have hla := kpair_value_mem hl' hsT
  obtain ⟨h₁, h₂, h₃⟩ := hE.2 s _ hsT (app_iff.2 hla)
  have hsE : s ∈ E ∩ T' ↔ s ∈ E := by rw [mem_inter_iff]; exact and_iff_left hs
  have hNl : s ∈ N ↔ l ‘ s = ∅ := by
    rw [hI.neg]
    exact ⟨fun h => IsFunction.unique hla h.2, fun h => ⟨hs, h ▸ hla⟩⟩
  have hLl : ∀ p, ⟨s, p⟩ₖ ∈ L ↔ p ∈ (ω : M) ×ˢ (ω : M) ∧ l ‘ s = p := fun p => by
    rw [hI.leaf]
    exact ⟨fun h => ⟨h.1.2, IsFunction.unique hla h.2⟩, fun h => ⟨⟨hs, h.1⟩, h.2 ▸ hla⟩⟩
  rw [hsE]
  rcases hnode s _ hsT (app_iff.2 hla) with ⟨⟨n, m, hb⟩, hno⟩ | ⟨hneg, t, ht, hu⟩ | hun
  · -- a basic test
    obtain ⟨hn, hm, hlb⟩ := isBasicLabel_iff.1 hb
    have hsN : s ∉ N := fun h => not_isNegLabel_of_isBasicLabel hb (isNegLabel_iff.2 (hNl.1 h))
    refine ⟨fun h => absurd h hsN, fun _ => (h₁ n m hb).trans ?_⟩
    rw [app_iff]
    constructor
    · intro h; exact .inr ⟨_, h, (hLl _).2 ⟨by simp [hn, hm], hlb⟩⟩
    · rintro (⟨t, -, h⟩ | ⟨p, hp, h⟩)
      · exact absurd ((hI.child t s).1 h).2 (hno t)
      · obtain rfl := ((hLl p).1 h).2; rwa [hlb] at hp
  · -- a complement
    have hl0 := isNegLabel_iff.1 hneg
    refine ⟨fun _ => (h₂ hneg).trans ?_, fun h => absurd (hNl.2 hl0) h⟩
    have htT' : t ∈ T' := (hT'.child_iff hT hs ht).2 fun p hp hpl => by
      exfalso
      obtain rfl := parent_unique hp ht
      have := (IsFunction.unique hla hpl).symm.trans hl0
      exact not_mem_empty (this ▸ mem_succ_self (∅ : M))
    constructor
    · rintro ⟨t', ht', hE'⟩ hR
      obtain rfl := hu t' ht'
      rcases hR with ⟨t₁, ht₁, h⟩ | ⟨p, -, h⟩
      · obtain rfl := hu t₁ ((hI.child _ _).1 h).2
        exact hE' (mem_inter_iff.1 ht₁).1
      · obtain ⟨hp, h⟩ := (hLl p).1 h
        obtain ⟨n, hn, m, hm, rfl⟩ := mem_prod_iff.1 hp
        exact not_isNegLabel_of_isBasicLabel (isBasicLabel_iff.2 ⟨hn, hm, h⟩) hneg
    · intro h
      exact ⟨t, ht, fun htE => h (.inl ⟨t, mem_inter_iff.2 ⟨htE, htT'⟩, (hI.child _ _).2
        ⟨⟨htT', hs⟩, ht⟩⟩)⟩
  · -- a union
    have hsN : s ∉ N := fun h => not_isNegLabel_of_isUnionLabel hun (isNegLabel_iff.2 (hNl.1 h))
    refine ⟨fun h => absurd h hsN, fun _ => (h₃ hun).trans ⟨?_, ?_⟩⟩
    · rintro ⟨t₀, ht₀, ht₀E⟩
      obtain ⟨S, hS⟩ := separation_exists E (fun t => IsChild T s t) (by clear * -; definability)
      obtain ⟨hn, hs'⟩ := mem_finSeq_iff'.1 (hT s hsT)
      have hend : ∀ t ∈ S, IsOrdinal (endNode ∅ t) := fun t ht => by
        obtain ⟨-, y, hy, rfl⟩ := (isChild_append_iff hs' hT).1 ((hS t).1 ht).2
        rw [endNode_append hn hs' hy]; exact IsOrdinal.of_mem hy
      obtain ⟨t, ht, hmin⟩ := exists_least_value (S := S) (fun t => endNode ∅ t)
        (by clear * -; definability) hend ⟨t₀, (hS t₀).2 ⟨ht₀E, ht₀⟩⟩
      obtain ⟨htE, hst⟩ := (hS t).1 ht
      have htT' : t ∈ T' := (hT'.child_iff hT hs hst).2 fun p hp _ =>
        ⟨x, hx, (hV t).2 htE, fun t' ⟨p', h₁', h₂', hlt⟩ ht'V => by
          obtain rfl := parent_unique h₂' hst
          exact hmin t' ((hS t').2 ⟨(hV t').1 ht'V, h₁'⟩) hlt⟩
      exact .inl ⟨t, mem_inter_iff.2 ⟨htE, htT'⟩, (hI.child _ _).2 ⟨⟨htT', hs⟩, hst⟩⟩
    · rintro (⟨t, ht, h⟩ | ⟨p, -, h⟩)
      · exact ⟨t, ((hI.child _ _).1 h).2, (mem_inter_iff.1 ht).1⟩
      · obtain ⟨hp, h⟩ := (hLl p).1 h
        obtain ⟨n, hn, m, hm, rfl⟩ := mem_prod_iff.1 hp
        exact absurd hun (not_isUnionLabel_of_isBasicLabel (isBasicLabel_iff.2 ⟨hn, hm, h⟩))

/-! ### Positions among siblings -/

lemma parent {T γ p t : M} (hT : T ⊆ finSeq γ) (h : IsChild T p t) :
    domain p ∈ (ω : M) ∧ p ∈ γ ^ domain p ∧ ∃ y ∈ γ, t = append p y := by
  obtain ⟨ht, -, -, hd, hr⟩ := isChild_iff.1 h
  obtain ⟨hn, ht'⟩ := mem_finSeq_iff'.1 (hT t ht)
  rw [hd] at hn ht'
  have hsub : domain p ⊆ succ (domain p) := by simp
  have hpγ : p ∈ γ ^ domain p := by
    have := restrict_mem_function' ht' hsub
    rwa [← hr] at this
  exact ⟨subset_omega_of_mem _ hn _ (mem_succ_self _), hpγ, ((isChild_append_iff hpγ hT).1 h).2⟩

lemma isOrdinal_endNode {γ t : M} (hγ : IsOrdinal γ) (ht : t ∈ finSeq γ) :
    IsOrdinal (endNode ∅ t) := by
  obtain ⟨n, hn, ht⟩ := mem_finSeq_iff.1 ht
  rcases zero_or_succ n hn with rfl | ⟨m, hm, rfl⟩
  · have : domain t = ∅ := by rw [domain_eq_of_mem_function ht, zero_def]
    rw [endNode, ite_eq_left this]; exact IsOrdinal.empty
  · rw [← append_eq ht, endNode_append hm (restrict_mem_function' ht (by simp))
      (value_mem ht (mem_succ_self m))]
    exact IsOrdinal.of_mem (value_mem ht (mem_succ_self m))

/-- The position of a node of `T'` among its siblings in `T'`. -/
structure IsPosition (T T' σ : M) : Prop where
  ord : ∀ t ∈ T', IsOrdinal (σ ‘ t)
  inj : ∀ p, ∀ t ∈ T', ∀ t' ∈ T', IsChild T p t → IsChild T p t' → (σ ‘ t = σ ‘ t') → t = t'
  lt : ∀ t ∈ T', ∀ t' ∈ T', Older T t' t → (σ ‘ t') ∈ (σ ‘ t)
  surj : ∀ t ∈ T', ∀ α ∈ σ ‘ t, ∃ t' ∈ T', Older T t' t ∧ (σ ‘ t' = α)

/-- Every node of the pruned tree has a position among its remaining siblings: the order type of the
older ones. -/
theorem exists_position {T T' γ : M} (hγ : IsOrdinal γ) (hT : T ⊆ finSeq γ) (hT' : T' ⊆ T) :
    ∃ σ : M, IsPosition T T' σ := by
  obtain ⟨B, hB⟩ := separation_exists (T' ×ˢ T') (fun p => Older T (kpair.π₁ p) (kpair.π₂ p))
    (by clear * -; definability)
  have hB' : ∀ t' t, ⟨t', t⟩ₖ ∈ B ↔ (t' ∈ T' ∧ t ∈ T') ∧ Older T t' t := fun t' t => by
    rw [hB, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  have ho : ∀ t ∈ T', IsOrdinal (endNode ∅ t) := fun t ht => isOrdinal_endNode hγ (hT t (hT' t ht))
  have hwf : WellFoundedOn T' B := fun S hS hne => by
    obtain ⟨z, hz, hmin⟩ := exists_least_value (S := S) (fun t => endNode ∅ t)
      (by clear * -; definability) (fun t ht => ho t (hS t ht)) hne
    refine ⟨z, hz, fun y hy h => ?_⟩
    obtain ⟨-, -, -, -, hlt⟩ := (hB' y z).1 h
    exact hmin y hy hlt
  obtain ⟨σ, hσ⟩ := exists_rank hwf
  have hlt : ∀ t ∈ T', ∀ t' ∈ T', Older T t' t → σ ‘ t' ∈ σ ‘ t := fun t ht t' ht' h =>
    hσ.lt ht ht' ((hB' _ _).2 ⟨⟨ht', ht⟩, h⟩)
  refine ⟨σ, fun t ht => (hσ.2.2 t ht).1, fun p t ht t' ht' h h' e => ?_, hlt, fun t ht α hα => ?_⟩
  · obtain ⟨hn, hp, y, hy, rfl⟩ := parent hT h
    obtain ⟨-, -, y', hy', rfl⟩ := parent hT h'
    have e₁ := endNode_append (r := ∅) hn hp hy
    have e₂ := endNode_append (r := ∅) hn hp hy'
    have := IsOrdinal.of_mem hy
    have := IsOrdinal.of_mem hy'
    rcases IsOrdinal.mem_trichotomy (α := y) (β := y') with h₁ | rfl | h₁
    · have := hlt _ ht' _ ht ⟨p, h, h', by rwa [e₁, e₂]⟩
      rw [e] at this; exact absurd this (mem_irrefl _)
    · rfl
    · have := hlt _ ht _ ht' ⟨p, h', h, by rwa [e₁, e₂]⟩
      rw [e] at this; exact absurd this (mem_irrefl _)
  · obtain ⟨S, hS⟩ := separation_exists T' (fun t' => Older T t' t ∧ α ∈ succ (σ ‘ t'))
      (by clear * -; definability)
    have hex : ∃ s, s ∈ S := by
      obtain ⟨y, hy, hyt, h⟩ := ((hσ.2.2 t ht).2 α).1 hα
      exact ⟨y, (hS y).2 ⟨hy, ((hB' _ _).1 hyt).2, h⟩⟩
    obtain ⟨z, hz, hmin⟩ := hwf S (fun s hs => ((hS s).1 hs).1) hex
    obtain ⟨hzT, hzt, hαz⟩ := (hS z).1 hz
    rcases mem_succ_iff.1 hαz with h | h
    · exact ⟨z, hzT, hzt, h.symm⟩
    · obtain ⟨y, hy, hyz, h'⟩ := ((hσ.2.2 z hzT).2 α).1 h
      obtain ⟨p, h₁, h₂, h₃⟩ := hzt
      obtain ⟨p', h₁', h₂', h₃'⟩ := ((hB' _ _).1 hyz).2
      obtain rfl := parent_unique h₁ h₂'
      have := ho t ht
      exact absurd hyz (hmin y ((hS y).2 ⟨hy, ⟨p, h₁', h₂, this.transitive _ h₃ _ h₃'⟩, h'⟩))

/-- The sequence of positions along `u`, with `0` in place of the positions in `t`. -/
noncomputable def posSeq (σ t θ u : M) : M := {p ∈ (ω : M) ×ˢ θ ; ∃ k ∈ domain u,
  (k ∈ domain t ∧ p = ⟨k, ∅⟩ₖ) ∨ (k ∉ domain t ∧ p = ⟨k, σ ‘ (u ↾ (succ k))⟩ₖ)}

lemma mem_posSeq_iff {σ t θ u p : M} : p ∈ posSeq σ t θ u ↔ p ∈ (ω : M) ×ˢ θ ∧ ∃ k ∈ domain u,
    (k ∈ domain t ∧ p = ⟨k, ∅⟩ₖ) ∨ (k ∉ domain t ∧ p = ⟨k, σ ‘ (u ↾ (succ k))⟩ₖ) := by
  simp only [posSeq, mem_sep_iff]

lemma posSeq_definable (σ t θ : M) : ℒₛₑₜ-function₁ (posSeq σ t θ) := by
  have : ℒₛₑₜ-relation (fun a u : M => ∀ p, p ∈ a ↔ p ∈ (ω : M) ×ˢ θ ∧ ∃ k ∈ domain u,
    (k ∈ domain t ∧ p = ⟨k, ∅⟩ₖ) ∨ (k ∉ domain t ∧ p = ⟨k, σ ‘ (u ↾ (succ k))⟩ₖ)) := by
    definability
  refine this.of_iff fun v => ?_
  simp only [mem_ext_iff (x := v 0), mem_posSeq_iff]
  exact Iff.rfl

/-- The nodes above `t` whose positions beyond `t` are below `θ` are mapped injectively into
`θ^{<ω}`. -/
theorem exists_posInjection {T T' γ σ t θ Q₀ : M} (hT : T ⊆ finSeq γ) (hT' : T' ⊆ T)
    (hTr : ∀ s ∈ T', ∀ k ∈ succ (domain s), s ↾ k ∈ T') (hσ : IsPosition T T' σ) (h0 : ∅ ∈ θ)
    (htT : t ∈ T') (hQ : ∀ u ∈ Q₀, u ∈ T' ∧ t ⊆ u ∧
      ∀ k ∈ domain u, k ∉ domain t → σ ‘ (u ↾ (succ k)) ∈ θ) :
    ∃ j : M, ∀ u ∈ Q₀, j ‘ u ∈ finSeq θ ∧ ∀ v ∈ Q₀, j ‘ u = j ‘ v → u = v := by
  obtain ⟨j, hj⟩ := exists_graph' Q₀ (posSeq σ t θ) (posSeq_definable σ t θ)
  have hsk : ∀ u ∈ T', ∀ k ∈ domain u, k ∈ (ω : M) ∧ succ k ∈ succ (domain u) ∧ succ k ⊆ domain u :=
    fun u hu k hk => by
      have hn := (mem_finSeq_iff'.1 (hT u (hT' u hu))).1
      have hno : IsOrdinal (domain u) := IsOrdinal.nat hn
      have hko : IsOrdinal k := IsOrdinal.of_mem hk
      have hsub : succ k ⊆ domain u := fun a ha => by
        rcases mem_succ_iff.1 ha with rfl | ha
        · exact hk
        · exact hno.transitive _ hk _ ha
      have := hko.succ
      refine ⟨subset_omega_of_mem _ hn _ hk, ?_, hsub⟩
      rcases IsOrdinal.subset_iff.1 hsub with h | h
      · exact mem_succ_iff.2 (.inl h)
      · exact mem_succ_iff.2 (.inr h)
  have hmem : ∀ u ∈ Q₀, posSeq σ t θ u ∈ θ ^ domain u := fun u hu => by
    obtain ⟨huT, htu, hθ⟩ := hQ u hu
    refine mem_function.intro (fun p hp => ?_) fun k hk => ?_
    · obtain ⟨hp, k, hk, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := mem_posSeq_iff.1 hp <;>
        exact kpair_mem_iff.2 ⟨hk, (kpair_mem_iff.1 hp).2⟩
    · have hkω := (hsk u huT k hk).1
      by_cases hkt : k ∈ domain t
      · refine ⟨∅, mem_posSeq_iff.2 ⟨kpair_mem_iff.2 ⟨hkω, h0⟩, k, hk, .inl ⟨hkt, rfl⟩⟩,
          fun y hy => ?_⟩
        obtain ⟨-, k', -, ⟨-, h⟩ | ⟨h', h⟩⟩ := mem_posSeq_iff.1 hy
        · exact (kpair_iff.1 h).2
        · exact absurd ((kpair_iff.1 h).1 ▸ hkt) h'
      · refine ⟨_, mem_posSeq_iff.2 ⟨kpair_mem_iff.2 ⟨hkω, hθ k hk hkt⟩, k, hk, .inr ⟨hkt, rfl⟩⟩,
          fun y hy => ?_⟩
        obtain ⟨-, k', -, ⟨h', h⟩ | ⟨-, h⟩⟩ := mem_posSeq_iff.1 hy
        · exact absurd ((kpair_iff.1 h).1 ▸ h') hkt
        · obtain ⟨rfl, h⟩ := kpair_iff.1 h; exact h
  have hval : ∀ u ∈ Q₀, ∀ k ∈ domain u, k ∉ domain t →
      (posSeq σ t θ u) ‘ k = σ ‘ (u ↾ (succ k)) := fun u hu k hk hkt => by
    obtain ⟨huT, htu, hθ⟩ := hQ u hu
    exact value_eq (hmem u hu) (mem_posSeq_iff.2 ⟨kpair_mem_iff.2 ⟨(hsk u huT k hk).1, hθ k hk hkt⟩,
      k, hk, .inr ⟨hkt, rfl⟩⟩)
  refine ⟨j, fun u hu => ⟨?_, fun v hv huv => ?_⟩⟩
  · rw [hj u hu]
    exact mem_finSeq_iff.2 ⟨_, (mem_finSeq_iff'.1 (hT u (hT' u (hQ u hu).1))).1, hmem u hu⟩
  rw [hj u hu, hj v hv] at huv
  obtain ⟨huT, htu, -⟩ := hQ u hu
  obtain ⟨hvT, htv, -⟩ := hQ v hv
  obtain ⟨hnω, huf⟩ := mem_finSeq_iff'.1 (hT u (hT' u huT))
  obtain ⟨-, hvf⟩ := mem_finSeq_iff'.1 (hT v (hT' v hvT))
  obtain ⟨-, htf⟩ := mem_finSeq_iff'.1 (hT t (hT' t htT))
  have hd : domain u = domain v := by
    rw [← domain_eq_of_mem_function (hmem u hu), huv, domain_eq_of_mem_function (hmem v hv)]
  have hch : ∀ w ∈ T', ∀ k ∈ domain w, IsChild T (w ↾ k) (w ↾ (succ k)) := fun w hw k hk => by
    obtain ⟨-, hwf⟩ := mem_finSeq_iff'.1 (hT w (hT' w hw))
    obtain ⟨-, hkw', hkw⟩ := hsk w hw k hk
    have hks : k ⊆ succ k := by simp
    have h₁ := restrict_mem_function' hwf hkw
    have h₂ := restrict_mem_function' hwf (fun a ha => hkw a (hks a ha))
    refine isChild_iff.2 ⟨hT' _ (hTr w hw _ hkw'), IsFunction.of_mem h₂, IsFunction.of_mem h₁,
      ?_, ?_⟩
    · rw [domain_eq_of_mem_function h₁, domain_eq_of_mem_function h₂]
    · rw [domain_eq_of_mem_function h₂, restrict_restrict_of_subset hks]
  have key : ∀ k ∈ (ω : M), k ⊆ domain u → u ↾ k = v ↾ k := by
    apply naturalNumber_induction
    · clear * -; definability
    · intro _; simp [zero_def]
    · intro k hk ih hku
      have hk' : k ∈ domain u := hku k (mem_succ_self k)
      have ih' := ih fun a ha => hku a (mem_succ_iff.2 (.inr ha))
      obtain ⟨-, h₁, -⟩ := hsk u huT k hk'
      have hkv := hd ▸ hk'
      obtain ⟨-, h₂, hkv'⟩ := hsk v hvT k hkv
      have hus := restrict_mem_function' huf hku
      have hvs := restrict_mem_function' hvf hkv'
      have hks : k ⊆ succ k := by simp
      by_cases hkt : k ∈ domain t
      · have e₁ := value_eq huf (htu _ (kpair_value_mem htf hkt))
        have e₂ := value_eq hvf (htv _ (kpair_value_mem htf hkt))
        rw [← append_eq hus, ← append_eq hvs, restrict_restrict_of_subset hks,
          restrict_restrict_of_subset hks, ih', value_restrict' huf hku (mem_succ_self k),
          value_restrict' hvf hkv' (mem_succ_self k), e₁, e₂]
      · refine hσ.inj (u ↾ k) _ (hTr u huT _ h₁) _ (hTr v hvT _ h₂) (hch u huT k hk')
          (ih' ▸ hch v hvT k hkv) ?_
        rw [← hval u hu k hk' hkt, ← hval v hv k hkv hkt, huv]
  have := key _ hnω (subset_refl _)
  have hu' : IsFunction u := IsFunction.of_mem huf
  have hv' : IsFunction v := IsFunction.of_mem hvf
  rwa [IsFunction.restrict_eq_self _ _ (subset_refl _), hd,
    IsFunction.restrict_eq_self _ _ (subset_refl _)] at this

/-! ### The dichotomy -/

/-- A family of sets of reals coded by nodes of a relational code in a part `Q₀` that is closed
under children and has an injection `j` into `θ^{<ω}`. As in `IsCodedFam`, `A` matters only for
`y ∈ Y` and reals `x`, where the code determines it. -/
def IsSmallFam (θ Y : M) (A : M → M → Prop) : Prop :=
  ∃ Q C N L Q₀ ν j : M, IsRelCode Q C L ∧ Q₀ ⊆ Q ∧ (∀ s ∈ Q₀, ∀ t, ⟨t, s⟩ₖ ∈ C → t ∈ Q₀) ∧
    (∀ s ∈ Q₀, j ‘ s ∈ finSeq θ ∧ ∀ t ∈ Q₀, j ‘ s = j ‘ t → s = t) ∧ (∀ y ∈ Y, ν ‘ y ∈ Q₀) ∧
    ∀ x ∈ (ω : M) ^ (ω : M), ∃ E, IsRelTruth Q C N L x E ∧ ∀ y ∈ Y, ν ‘ y ∈ E ↔ A y x

/-- **The dichotomy**: either `B` itself has a small code, or some irredundant sequence of length
`θ` has one. -/
theorem small_dichotomy (hM : M ⊨ ZF) {θ B : M} (hθ : IsOrdinal θ) (h0 : ∅ ∈ θ)
    (hB : IsInfBorel ((ω : M) ^ (ω : M)) B) :
    IsSmallFam θ {∅} (fun _ x => x ∈ B) ∨ ∃ A : M → M → Prop, IsSmallFam θ θ A ∧
      ∀ α ∈ θ, ∃ x ∈ (ω : M) ^ (ω : M), A α x ∧ ∀ β ∈ α, ¬ A β x := by
  obtain ⟨c, ⟨T, l, hc, hBT⟩, hcB⟩ := hB
  obtain ⟨⟨⟨γ, w, hγ, hw, hTγ⟩, ⟨s₀, hs₀⟩, hTr⟩, hwf, ⟨Yl, hl⟩, hnode⟩ := id hBT
  obtain rfl := isOmega_iff.1 hw
  have hγo := isOrd_iff.1 hγ
  have hT : T ⊆ finSeq γ := fun s hs => by
    obtain ⟨n, hn, h⟩ := hTγ s hs; exact mem_finSeq_iff.2 ⟨n, hn, isFunc_iff.1 h⟩
  have hTr' : ∀ s ∈ T, ∀ k ∈ succ (domain s), s ↾ k ∈ T := fun s hs k hk => by
    have hsf : IsFunction s := IsFunction.of_mem (mem_finSeq_iff'.1 (hT s hs)).2
    rcases mem_succ_iff.1 hk with rfl | hk
    · rwa [IsFunction.restrict_eq_self _ _ (subset_refl _)]
    · exact hTr s _ k _ hs (hasDom_iff.2 ⟨hsf, rfl⟩) hk (isRestr_iff.2 rfl)
  obtain ⟨V, hV⟩ := exists_isEval hM hBT
  obtain ⟨T', hT'⟩ := exists_isPruned T l V
  have hTT : T' ⊆ T := fun s hs => ((hT' s).1 hs).1
  have hTr'' : ∀ s ∈ T', ∀ k ∈ succ (domain s), s ↾ k ∈ T' := fun s hs k hk =>
    hT'.restrict hT hTr' hs hk
  have h0T : (∅ : M) ∈ T' := by
    have h : (∅ : M) ∈ T := by
      have := hTr' s₀ hs₀ ∅ (by
        have : IsOrdinal (domain s₀) := IsOrdinal.nat (mem_finSeq_iff'.1 (hT s₀ hs₀)).1
        rcases IsOrdinal.subset_iff.1 (empty_subset (domain s₀)) with h | h
        · exact mem_succ_iff.2 (.inl h)
        · exact mem_succ_iff.2 (.inr h))
      rwa [restrict_empty_eq] at this
    exact (hT' _).2 ⟨h, by simp⟩
  obtain ⟨C, N, L, hI⟩ := exists_prunedCode (l := l) hwf hTT
  obtain ⟨σ, hσ⟩ := exists_position hγo hT hTT
  have hch : ∀ w ∈ T', ∀ k ∈ domain w, IsChild T (w ↾ k) (w ↾ (succ k)) ∧ w ↾ k ∈ T' ∧
      w ↾ (succ k) ∈ T' := fun w hw k hk => by
    obtain ⟨hn, hwf⟩ := mem_finSeq_iff'.1 (hT w (hTT w hw))
    have hno : IsOrdinal (domain w) := IsOrdinal.nat hn
    have hko : IsOrdinal k := IsOrdinal.of_mem hk
    have hkw : succ k ⊆ domain w := fun a ha => by
      rcases mem_succ_iff.1 ha with rfl | ha
      · exact hk
      · exact hno.transitive _ hk _ ha
    have hks : k ⊆ succ k := by simp
    have hkw' : succ k ∈ succ (domain w) := by
      have := hko.succ
      rcases IsOrdinal.subset_iff.1 hkw with h | h
      · exact mem_succ_iff.2 (.inl h)
      · exact mem_succ_iff.2 (.inr h)
    have h₁ := restrict_mem_function' hwf hkw
    have h₂ := restrict_mem_function' hwf (fun a ha => hkw a (hks a ha))
    have h₃ := hTr'' w hw _ hkw'
    refine ⟨isChild_iff.2 ⟨hTT _ h₃, IsFunction.of_mem h₂, IsFunction.of_mem h₁, ?_, ?_⟩,
      hTr'' w hw k (mem_succ_iff.2 (.inr hk)), h₃⟩
    · rw [domain_eq_of_mem_function h₁, domain_eq_of_mem_function h₂]
    · rw [domain_eq_of_mem_function h₂, restrict_restrict_of_subset hks]
  -- the truth sets
  have htruth : ∀ x ∈ (ω : M) ^ (ω : M), ∃ E, IsRelTruth T' C N L x E ∧
      ∀ s ∈ T', (s ∈ E ↔ ⟨s, x⟩ₖ ∈ V) := fun x hx => by
    obtain ⟨E, hE, hEV⟩ := hV x hx
    refine ⟨_, hI.truth hγo hBT hT hT' hx hE hEV, fun s hs => ?_⟩
    rw [mem_inter_iff, hEV]; exact and_iff_left hs
  have hBV : ∀ x ∈ (ω : M) ^ (ω : M), (⟨∅, x⟩ₖ ∈ V ↔ x ∈ B) := fun x hx => by
    obtain ⟨E, hE, hEV⟩ := hV x hx
    rw [hEV, ← mem_iff_mem (x := x), hcB]
    constructor
    · intro h; exact ⟨hx, T, l, E, ∅, hc, hE, isEmp_iff.2 rfl, h⟩
    · rintro ⟨-, T₁, l₁, E₁, z, hc₁, hE₁, hz, hzE⟩
      obtain ⟨rfl, rfl⟩ := kpair_iff.1 ((isOPair_iff.1 hc).symm.trans (isOPair_iff.1 hc₁))
      obtain rfl := isEmp_iff.1 hz
      exact hE₁.eq hM hBT hE ▸ hzE
  obtain ⟨D, hD⟩ := separation_exists T' (fun t => ∃ s ∈ T', IsChild T t s ∧ σ ‘ s ∉ θ)
    (by clear * -; definability)
  by_cases hex : ∃ t, t ∈ D
  · -- some node has a child in a position at least `θ`
    right
    obtain ⟨t, htD, hmax⟩ := hwf D (fun t ht => hTT t ((hD t).1 ht).1) hex
    obtain ⟨htT, s, hsT, hts, hsθ⟩ := (hD t).1 htD
    have hso := hσ.ord s hsT
    have hθs : ∀ α ∈ θ, α ∈ σ ‘ s := fun α hα => by
      rcases IsOrdinal.mem_trichotomy (α := θ) (β := σ ‘ s) with h | h | h
      · exact hso.transitive _ h _ hα
      · exact h ▸ hα
      · exact absurd h hsθ
    -- the child of `t` with position `α`
    have hc : ∀ α ∈ θ, ∃ u ∈ T', Older T u s ∧ IsChild T t u ∧ σ ‘ u = α := fun α hα => by
      obtain ⟨u, hu, hus, e⟩ := hσ.surj s hsT α (hθs α hα)
      obtain ⟨p, h₁, h₂, h₃⟩ := hus
      obtain rfl := parent_unique h₂ hts
      exact ⟨u, hu, ⟨p, h₁, h₂, h₃⟩, h₁, e⟩
    obtain ⟨ν, hν⟩ := separation_exists (θ ×ˢ T') (fun p => ∃ u, IsChild T t u ∧ p = ⟨σ ‘ u, u⟩ₖ)
      (by clear * -; definability)
    have hνv : ∀ α ∈ θ, ν ‘ α ∈ T' ∧ IsChild T t (ν ‘ α) ∧ σ ‘ (ν ‘ α) = α := fun α hα => by
      obtain ⟨u, hu, -, htu, rfl⟩ := hc α hα
      have : ν ‘ (σ ‘ u) = u := by
        refine value_eq_of_unique ((hν _).2 ⟨kpair_mem_iff.2 ⟨hα, hu⟩, u, htu, rfl⟩) fun v hv => ?_
        obtain ⟨h, v', hv', h'⟩ := (hν _).1 hv
        obtain ⟨e, rfl⟩ := kpair_iff.1 h'
        exact hσ.inj t _ (kpair_mem_iff.1 h).2 u hu hv' htu e.symm
      rw [this]; exact ⟨hu, htu, rfl⟩
    -- the nodes above some of these children
    obtain ⟨Q₀, hQ₀⟩ := separation_exists T' (fun u => ∃ α ∈ θ, ν ‘ α ⊆ u)
      (by clear * -; definability)
    have htdom : ∀ α ∈ θ, domain (ν ‘ α) = succ (domain t) ∧ t ⊆ ν ‘ α ∧
        IsFunction (ν ‘ α) := fun α hα => by
      obtain ⟨-, -, hf, hd, hr⟩ := isChild_iff.1 (hνv α hα).2.1
      exact ⟨hd, by rw [hr]; exact restrict_subset _ _, hf⟩
    have hQpos : ∀ u ∈ Q₀, u ∈ T' ∧ t ⊆ u ∧
        ∀ k ∈ domain u, k ∉ domain t → σ ‘ (u ↾ (succ k)) ∈ θ := fun u hu => by
      obtain ⟨huT, α, hα, hαu⟩ := (hQ₀ u).1 hu
      obtain ⟨hd, htα, hαf⟩ := htdom α hα
      have htu : t ⊆ u := fun p hp => hαu p (htα p hp)
      refine ⟨huT, htu, fun k hk hkt => ?_⟩
      by_contra hcon
      obtain ⟨h₁, h₂, h₃⟩ := hch u huT k hk
      have hkD : u ↾ k ∈ D := (hD _).2 ⟨h₂, _, h₃, h₁, hcon⟩
      obtain ⟨hnt, htf⟩ := mem_finSeq_iff'.1 (hT t (hTT t htT))
      obtain ⟨hnu, huf⟩ := mem_finSeq_iff'.1 (hT u (hTT u huT))
      have hko : IsOrdinal k := IsOrdinal.nat (subset_omega_of_mem _ hnu _ hk)
      have hto : IsOrdinal (domain t) := IsOrdinal.nat hnt
      have huo : IsOrdinal (domain u) := IsOrdinal.nat hnu
      have htk : domain t ⊆ k := by
        rcases IsOrdinal.mem_trichotomy (α := domain t) (β := k) with h | h | h
        · exact hko.transitive _ h
        · exact h ▸ subset_refl _
        · exact absurd h hkt
      have htuk : t ⊆ u ↾ k := fun p hp => by
        obtain ⟨i, hi, y, -, rfl⟩ := mem_prod_iff.1 (subset_prod_of_mem_function htf p hp)
        exact kpair_mem_restrict_iff.2 ⟨htu _ hp, htk i hi⟩
      have e := hmax _ hkD htuk
      -- then `k` is the length of `t`, and `u ↾ (k + 1)` is one of the chosen children
      have hke : k = domain t := by
        rw [← e, domain_eq_of_mem_function (restrict_mem_function' huf (huo.transitive _ hk))]
      have hue : u ↾ (succ k) = ν ‘ α := by
        have hf : ν ‘ α ∈ γ ^ succ k := by
          have := (mem_finSeq_iff'.1 (hT _ (hTT _ (hνv α hα).1))).2
          rwa [hd, ← hke] at this
        have hku : succ k ⊆ domain u := fun a ha => by
          rcases mem_succ_iff.1 ha with rfl | ha
          · exact hk
          · exact huo.transitive _ hk _ ha
        refine (function_eq_of_subset hf (restrict_mem_function' huf hku) fun p hp => ?_).symm
        obtain ⟨i, hi, y, -, rfl⟩ := mem_prod_iff.1 (subset_prod_of_mem_function hf p hp)
        exact kpair_mem_restrict_iff.2 ⟨hαu _ hp, hi⟩
      rw [hue, (hνv α hα).2.2] at hcon
      exact hcon hα
    obtain ⟨j, hj⟩ := exists_posInjection hT hTT hTr'' hσ h0 htT hQpos
    refine ⟨fun α x => ⟨ν ‘ α, x⟩ₖ ∈ V, ⟨T', C, N, L, Q₀, ν, j, hI.isCode,
      fun u hu => ((hQ₀ u).1 hu).1,
      fun u hu v hvu => ?_, hj, fun α hα => (hQ₀ _).2 ⟨(hνv α hα).1, α, hα, subset_refl _⟩,
      fun x hx => ?_⟩, fun α hα => ?_⟩
    · obtain ⟨-, α, hα, hαu⟩ := (hQ₀ u).1 hu
      obtain ⟨⟨hv, -⟩, huv⟩ := (hI.child _ _).1 hvu
      refine (hQ₀ v).2 ⟨hv, α, hα, fun p hp => ?_⟩
      have := hαu p hp
      rw [(isChild_iff.1 huv).2.2.2.2] at this
      exact restrict_subset _ _ _ this
    · obtain ⟨E, hE, hEV⟩ := htruth x hx
      exact ⟨E, hE, fun α hα => hEV _ (hνv α hα).1⟩
    · -- irredundancy; `t` is a union node because it has at least two children
      have hlt := isFunc_iff.1 hl
      have hunion : ⟨t, succ ∅⟩ₖ ∈ l := by
        have hla := kpair_value_mem hlt (hTT t htT)
        obtain ⟨u, hu, hus, htu, e⟩ := hc α hα
        have hne : u ≠ s := fun h => hsθ (by rw [← h, e]; exact hα)
        rcases hnode t _ (hTT t htT) (app_iff.2 hla) with ⟨-, h⟩ | ⟨-, t₁, -, h⟩ | h
        · exact absurd hts (h s)
        · exact absurd ((h u htu).trans (h s hts).symm) hne
        · exact isUnionLabel_iff.1 h ▸ hla
      obtain ⟨hαT, htα, hσα⟩ := hνv α hα
      obtain ⟨x, hx, hxV, hxo⟩ := (hT'.child_iff hT htT htα).1 hαT t htα hunion
      refine ⟨x, hx, hxV, fun β hβ => hxo _ ?_⟩
      rw [← hσα] at hβ
      obtain ⟨u, hu, hua, e⟩ := hσ.surj _ hαT β hβ
      have hβθ : β ∈ θ := hθ.transitive _ hα _ (hσα ▸ hβ)
      obtain ⟨hβT, htβ, hσβ⟩ := hνv β hβθ
      obtain ⟨p, h₁, h₂, h₃⟩ := hua
      obtain rfl := parent_unique h₂ htα
      have : ν ‘ β = u := hσ.inj p _ hβT u hu htβ h₁ (hσβ.trans e.symm)
      rw [this]; exact ⟨p, h₁, h₂, h₃⟩
  · -- all positions are below `θ`
    left
    have hpos : ∀ u ∈ T', u ∈ T' ∧ (∅ : M) ⊆ u ∧
        ∀ k ∈ domain u, k ∉ domain (∅ : M) → σ ‘ (u ↾ (succ k)) ∈ θ := fun u hu =>
      ⟨hu, empty_subset u, fun k hk _ => by
        by_contra hcon
        obtain ⟨h₁, h₂, h₃⟩ := hch u hu k hk
        exact hex ⟨_, (hD _).2 ⟨h₂, _, h₃, h₁, hcon⟩⟩⟩
    obtain ⟨j, hj⟩ := exists_posInjection hT hTT hTr'' hσ h0 h0T hpos
    obtain ⟨ν, hν⟩ := exists_graph' ({∅} : M) (fun _ => ∅) (by definability)
    refine ⟨T', C, N, L, T', ν, j, hI.isCode, subset_refl _,
      fun s _ t h => ((hI.child _ _).1 h).1.1,
      hj, fun y hy => by rw [hν y hy]; exact h0T, fun x hx => ?_⟩
    obtain ⟨E, hE, hEV⟩ := htruth x hx
    exact ⟨E, hE, fun y hy => by rw [hν y hy, hEV _ h0T, hBV x hx]⟩

end ADPlus
