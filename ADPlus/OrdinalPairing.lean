import ADPlus.Description

/-!
# Gödel's pairing of ordinals

`opair α β` is the order type of the set of pairs of ordinals that precede `⟨α, β⟩` when pairs are
ordered by their maximum, then by the first and then by the second coordinate. It is definable
without parameters and injective, and `α, β ≤ opair α β`.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

section opair
variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {K : Set M} {k : ℕ}

lemma ord_union {α β : M} (hα : IsOrdinal α) (hβ : IsOrdinal β) : IsOrdinal (α ∪ β) := by
  rcases IsOrdinal.subset_or_supset α β with h | h
  · rwa [show α ∪ β = β from by ext x; simp only [mem_union_iff]; exact ⟨fun h' => h'.elim (h x)
      id, .inr⟩]
  · rwa [show α ∪ β = α from by ext x; simp only [mem_union_iff]; exact ⟨fun h' =>
      h'.elim id (h x), .inl⟩]

lemma ord_mem_of_subset_of_mem {α β γ : M} (hα : IsOrdinal α) (hγ : IsOrdinal γ) (h : α ⊆ β)
    (h' : β ∈ γ) : α ∈ γ := by
  have hβ : IsOrdinal β := .of_mem h'
  rcases IsOrdinal.subset_iff.1 h with rfl | h
  · exact h'
  · exact hγ.transitive _ h' _ h

/-- `p` precedes `q` in Gödel's order of pairs of ordinals. -/
def GLT (p q : M) : Prop :=
  kpair.π₁ p ∪ kpair.π₂ p ∈ kpair.π₁ q ∪ kpair.π₂ q ∨
    (kpair.π₁ p ∪ kpair.π₂ p = kpair.π₁ q ∪ kpair.π₂ q ∧
      (kpair.π₁ p ∈ kpair.π₁ q ∨ (kpair.π₁ p = kpair.π₁ q ∧ kpair.π₂ p ∈ kpair.π₂ q)))

instance GLT.kdefinable : KDef₂ K (GLT : M → M → Prop) := by unfold GLT; kdefinability

instance GLT.definable : ℒₛₑₜ-relation[M] GLT := by unfold GLT; definability

/-- `E` is Gödel's order on `δ × δ`, and `ρ` its rank function. -/
def IsGodel (δ E ρ : M) : Prop :=
  (∀ x y, ⟨x, y⟩ₖ ∈ E ↔ (x ∈ δ ×ˢ δ ∧ y ∈ δ ×ˢ δ) ∧ GLT x y) ∧ IsRankFunction (δ ×ˢ δ) E ρ

instance IsGodel.kdefinable : KDef₃ K (IsGodel : M → M → M → Prop) := by
  unfold IsGodel; kdefinability

/-- **Gödel's pairing function** on the ordinals of `M`. -/
noncomputable def opair (α β : M) : M := the fun y => ∃ δ E ρ, IsOrdinal δ ∧ α ∈ δ ∧ β ∈ δ ∧
  IsGodel δ E ρ ∧ y = ρ ‘ ⟨α, β⟩ₖ

instance opair.kdefinable : KFun₂ K (opair : M → M → M) :=
  KFun.the (P := fun v y => ∃ δ E ρ, IsOrdinal δ ∧ v 0 ∈ δ ∧ v 1 ∈ δ ∧
    IsGodel δ E ρ ∧ y = ρ ‘ ⟨v 0, v 1⟩ₖ) (by kdefinability)

instance opair.definable : ℒₛₑₜ-function₂[M] opair :=
  KDef.definable (opair.kdefinable (K := (∅ : Set M)))

lemma glt_wf {δ : M} (hδ : IsOrdinal δ) {S : M} (hS : S ⊆ δ ×ˢ δ) (hne : ∃ x, x ∈ S) :
    ∃ z ∈ S, ∀ y ∈ S, ¬ GLT y z := by
  have h₁ : ∀ p ∈ S, IsOrdinal (kpair.π₁ p) ∧ IsOrdinal (kpair.π₂ p) := fun p hp => by
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.1 (hS p hp)
    simpa using ⟨IsOrdinal.of_mem hx, IsOrdinal.of_mem hy⟩
  obtain ⟨p, hp, hpm⟩ := exists_least_value (S := S) (fun p => kpair.π₁ p ∪ kpair.π₂ p)
    (by definability) (fun p hp => ord_union (h₁ p hp).1 (h₁ p hp).2) hne
  obtain ⟨S₁, hS₁⟩ := separation_exists S
    (fun q => kpair.π₁ q ∪ kpair.π₂ q = kpair.π₁ p ∪ kpair.π₂ p) (by definability)
  obtain ⟨q, hq, hqm⟩ := exists_least_value (S := S₁) (fun p => kpair.π₁ p) (by definability)
    (fun q hq => (h₁ q ((hS₁ q).1 hq).1).1) ⟨p, (hS₁ p).2 ⟨hp, rfl⟩⟩
  obtain ⟨S₂, hS₂⟩ := separation_exists S₁ (fun r => kpair.π₁ r = kpair.π₁ q) (by definability)
  obtain ⟨r, hr, hrm⟩ := exists_least_value (S := S₂) (fun p => kpair.π₂ p) (by definability)
    (fun r hr => (h₁ r ((hS₁ r).1 ((hS₂ r).1 hr).1).1).2) ⟨q, (hS₂ q).2 ⟨hq, rfl⟩⟩
  obtain ⟨hr₁, hrq⟩ := (hS₂ r).1 hr
  obtain ⟨hrS, hrp⟩ := (hS₁ r).1 hr₁
  refine ⟨r, hrS, fun y hy h => ?_⟩
  rcases h with h | ⟨h, h'⟩
  · exact hpm y hy (hrp ▸ h)
  · have hy₁ := (hS₁ y).2 ⟨hy, h.trans hrp⟩
    rcases h' with h' | ⟨h', h''⟩
    · exact hqm y hy₁ (hrq ▸ h')
    · exact hrm y ((hS₂ y).2 ⟨hy₁, h'.trans hrq⟩) h''

lemma IsGodel.wf {δ E ρ : M} (hδ : IsOrdinal δ) (h : IsGodel δ E ρ) :
    WellFoundedOn (δ ×ˢ δ) E := fun S hS hne => by
  obtain ⟨z, hz, hmin⟩ := glt_wf hδ hS hne
  exact ⟨z, hz, fun y hy hyz => hmin y hy ((h.1 _ _).1 hyz).2⟩

lemma exists_isGodel {δ : M} (hδ : IsOrdinal δ) : ∃ E ρ : M, IsGodel δ E ρ := by
  obtain ⟨E, hE⟩ := separation_exists ((δ ×ˢ δ) ×ˢ (δ ×ˢ δ))
    (fun p => GLT (kpair.π₁ p) (kpair.π₂ p)) (by definability)
  have hE' : ∀ x y, ⟨x, y⟩ₖ ∈ E ↔ (x ∈ δ ×ˢ δ ∧ y ∈ δ ×ˢ δ) ∧ GLT x y := fun x y => by
    rw [hE, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  obtain ⟨ρ, hρ⟩ := exists_rank (X := δ ×ˢ δ) (E := E) fun S hS hne => by
    obtain ⟨z, hz, hmin⟩ := glt_wf hδ hS hne
    exact ⟨z, hz, fun y hy hyz => hmin y hy ((hE' _ _).1 hyz).2⟩
  exact ⟨E, ρ, hE', hρ⟩

/-- Predecessors in Gödel's order stay in `δ × δ`. -/
lemma GLT.mem_prod {δ δ' p q : M} (hδ : IsOrdinal δ) (hδ' : IsOrdinal δ') (h : GLT p q)
    (hp : p ∈ δ' ×ˢ δ') (hq : q ∈ δ ×ˢ δ) : p ∈ δ ×ˢ δ := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.1 hp
  obtain ⟨c, hc, d, hd, rfl⟩ := mem_prod_iff.1 hq
  have hao := IsOrdinal.of_mem ha
  have hbo := IsOrdinal.of_mem hb
  have hco := IsOrdinal.of_mem hc
  have hdo := IsOrdinal.of_mem hd
  have hcd : c ∪ d ∈ δ := by
    rcases IsOrdinal.subset_or_supset c d with h | h
    · rwa [show c ∪ d = d from by ext x; simp only [mem_union_iff]; exact ⟨fun h' => h'.elim (h x)
        id, .inr⟩]
    · rwa [show c ∪ d = c from by ext x; simp only [mem_union_iff]; exact ⟨fun h' =>
        h'.elim id (h x), .inl⟩]
  have hab : a ∪ b ∈ δ := by
    simp only [GLT, kpair.π₁_kpair, kpair.π₂_kpair] at h
    rcases h with h | ⟨h, -⟩
    · exact hδ.transitive _ hcd _ h
    · exact h ▸ hcd
  exact kpair_mem_iff.2 ⟨ord_mem_of_subset_of_mem hao hδ (fun x hx => mem_union_iff.2 (.inl hx))
      hab,
    ord_mem_of_subset_of_mem hbo hδ (fun x hx => mem_union_iff.2 (.inr hx)) hab⟩

lemma IsGodel.coherent {δ δ' E E' ρ ρ' : M} (hδ : IsOrdinal δ) (hδ' : IsOrdinal δ')
    (h : IsGodel δ E ρ) (h' : IsGodel δ' E' ρ') (hs : δ ⊆ δ') : ∀ x ∈ δ ×ˢ δ, ρ ‘ x = ρ' ‘ x := by
  have hsub : δ ×ˢ δ ⊆ δ' ×ˢ δ' := prod_subset_prod_of_subset hs hs
  refine h.2.eq (h.wf hδ) h'.2 hsub fun x hx y => ?_
  rw [h.1, h'.1]
  exact ⟨fun ⟨hy, _, hyx⟩ => ⟨hyx.mem_prod hδ hδ' hy hx, ⟨hyx.mem_prod hδ hδ' hy hx, hx⟩, hyx⟩,
    fun ⟨hy, _, hyx⟩ => ⟨hsub _ hy, ⟨hsub _ hy, hsub _ hx⟩, hyx⟩⟩

lemma opair_eq {δ E ρ α β : M} (hδ : IsOrdinal δ) (h : IsGodel δ E ρ) (hα : α ∈ δ) (hβ : β ∈ δ) :
    opair α β = ρ ‘ ⟨α, β⟩ₖ := by
  refine the_eq ⟨δ, E, ρ, hδ, hα, hβ, h, rfl⟩ ?_
  rintro z ⟨δ', E', ρ', hδ', hα', hβ', h', rfl⟩
  rcases IsOrdinal.subset_or_supset δ δ' with hs | hs
  · exact (h.coherent hδ hδ' h' hs _ (kpair_mem_iff.2 ⟨hα, hβ⟩)).symm
  · exact h'.coherent hδ' hδ h hs _ (kpair_mem_iff.2 ⟨hα', hβ'⟩)

lemma exists_ord_above {α β α' β' : M} (hα : IsOrdinal α) (hβ : IsOrdinal β) (hα' : IsOrdinal α')
    (hβ' : IsOrdinal β') : ∃ δ : M, IsOrdinal δ ∧ α ∈ δ ∧ β ∈ δ ∧ α' ∈ δ ∧ β' ∈ δ := by
  have h := ord_union (ord_union hα hβ) (ord_union hα' hβ')
  refine ⟨_, h.succ, ?_, ?_, ?_, ?_⟩ <;>
    exact ord_mem_of_subset_of_mem ‹_› h.succ (fun x hx => by simp [hx]) (mem_succ_self _)

lemma opair_ordinal {α β : M} (hα : IsOrdinal α) (hβ : IsOrdinal β) : IsOrdinal (opair α β) := by
  obtain ⟨δ, hδ, h₁, h₂, -, -⟩ := exists_ord_above hα hβ hα hβ
  obtain ⟨E, ρ, h⟩ := exists_isGodel hδ
  rw [opair_eq hδ h h₁ h₂]; exact (h.2.2.2 _ (kpair_mem_iff.2 ⟨h₁, h₂⟩)).1

lemma opair_lt {α β α' β' : M} (hα : IsOrdinal α) (hβ : IsOrdinal β) (hα' : IsOrdinal α')
    (hβ' : IsOrdinal β') (hlt : GLT (⟨α, β⟩ₖ : M) ⟨α', β'⟩ₖ) : opair α β ∈ opair α' β' := by
  obtain ⟨δ, hδ, h₁, h₂, h₃, h₄⟩ := exists_ord_above hα hβ hα' hβ'
  obtain ⟨E, ρ, h⟩ := exists_isGodel hδ
  rw [opair_eq hδ h h₁ h₂, opair_eq hδ h h₃ h₄]
  have h12 := kpair_mem_iff.2 ⟨h₁, h₂⟩
  have h34 := kpair_mem_iff.2 ⟨h₃, h₄⟩
  exact h.2.lt h34 h12 ((h.1 _ _).2 ⟨⟨h12, h34⟩, hlt⟩)

lemma opair_inj {α β α' β' : M} (hα : IsOrdinal α) (hβ : IsOrdinal β) (hα' : IsOrdinal α')
    (hβ' : IsOrdinal β') (h : opair α β = opair α' β') : α = α' ∧ β = β' := by
  have hn : ¬ GLT (⟨α, β⟩ₖ : M) ⟨α', β'⟩ₖ := fun h' =>
    mem_irrefl _ (h ▸ opair_lt hα hβ hα' hβ' h')
  have hn' : ¬ GLT (⟨α', β'⟩ₖ : M) ⟨α, β⟩ₖ := fun h' =>
    mem_irrefl _ (h ▸ opair_lt hα' hβ' hα hβ h')
  simp only [GLT, kpair.π₁_kpair, kpair.π₂_kpair, not_or, not_and] at hn hn'
  have := ord_union hα hβ
  have := ord_union hα' hβ'
  have hm : α ∪ β = α' ∪ β' := by
    rcases IsOrdinal.mem_trichotomy (α := α ∪ β) (β := α' ∪ β') with h | h | h
    exacts [absurd h hn.1, h, absurd h hn'.1]
  have h₁ := hn.2 hm
  have h₂ := hn'.2 hm.symm
  have hαα : α = α' := by
    rcases IsOrdinal.mem_trichotomy (α := α) (β := α') with h | h | h
    exacts [absurd h h₁.1, h, absurd h h₂.1]
  refine ⟨hαα, ?_⟩
  rcases IsOrdinal.mem_trichotomy (α := β) (β := β') with h | h | h
  exacts [absurd h (h₁.2 hαα), h, absurd h (h₂.2 hαα.symm)]

lemma union_mono_cases {α β α' β' : M} (hα : IsOrdinal α) (hβ : IsOrdinal β) (hα' : IsOrdinal α')
    (hβ' : IsOrdinal β') (h : α ⊆ α') (h' : β ⊆ β') : α ∪ β ∈ α' ∪ β' ∨ α ∪ β = α' ∪ β' := by
  have := ord_union hα hβ
  have := ord_union hα' hβ'
  exact (IsOrdinal.subset_iff.1 fun x hx => mem_union_iff.2
    ((mem_union_iff.1 hx).imp (h x) (h' x))).symm

lemma subset_opair_left {α β : M} (hα : IsOrdinal α) (hβ : IsOrdinal β) : α ⊆ opair α β := by
  suffices h : ∀ α : Ordinal M, α.val ⊆ opair α.val β from h (IsOrdinal.toOrdinal α)
  refine transfinite_induction (P := fun α : M => α ⊆ opair α β) (by definability) fun α ih x hx =>
      ?_
  have hx' : IsOrdinal x := .of_mem hx
  refine ord_mem_of_subset_of_mem hx' (opair_ordinal α.ordinal hβ) (ih (IsOrdinal.toOrdinal x) hx)
    (opair_lt hx' hβ α.ordinal hβ ?_)
  have := union_mono_cases hx' hβ α.ordinal hβ (α.ordinal.transitive _ hx) (subset_refl β)
  simpa [GLT, hx] using this

lemma subset_opair_right {α β : M} (hα : IsOrdinal α) (hβ : IsOrdinal β) : β ⊆ opair α β := by
  suffices h : ∀ β : Ordinal M, β.val ⊆ opair α β.val from h (IsOrdinal.toOrdinal β)
  refine transfinite_induction (P := fun β : M => β ⊆ opair α β) (by definability) fun β ih x hx =>
      ?_
  have hx' : IsOrdinal x := .of_mem hx
  refine ord_mem_of_subset_of_mem hx' (opair_ordinal hα β.ordinal) (ih (IsOrdinal.toOrdinal x) hx)
    (opair_lt hα hx' hα β.ordinal ?_)
  have := union_mono_cases hα hx' hα β.ordinal (subset_refl α) (β.ordinal.transitive _ hx)
  simpa [GLT, hx] using this

end opair

end ADPlus
