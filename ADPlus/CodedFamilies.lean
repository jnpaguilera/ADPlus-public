import ADPlus.BooleanGraph
import ADPlus.Wadge

/-!
# Families of sets of reals with relational codes

`IsCodedFam Y A`: one relational code has, for each `y ∈ Y`, a node that is true exactly at the
reals `x` with `A y x`. Such families are closed under complements of unions (`IsCodedFam.nor`),
under the projections `z ↦ z_i` of coded sequences (`IsCodedFam.proj`) and under preimages by
continuous functions (`IsCodedFam.preimage`). The index set is part of the code, so that a whole
sequence of sets is coded at once and no choice of codes is made.

`A` may be any relation in Lean. Nothing external enters: by uniqueness of truth sets, the
relation is given on `Y` by a set of the model (`IsCodedFam.exists_set`).
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Coded families -/

/-- The family of sets of reals `A y`, for `y ∈ Y`, has a relational code: `ν(y)` is a node that is
true exactly at the members of `A y`. `A` is any relation in Lean, but matters only for `y ∈ Y` and
reals `x`, and there it is given by a set of the model (`IsCodedFam.exists_set`). -/
def IsCodedFam (Y : M) (A : M → M → Prop) : Prop :=
  ∃ Q C N L ν : M, WO Q ∧ IsRelCode Q C L ∧ (∀ y ∈ Y, ν ‘ y ∈ Q) ∧
    ∀ x ∈ (ω : M) ^ (ω : M), ∃ E, IsRelTruth Q C N L x E ∧ ∀ y ∈ Y, ν ‘ y ∈ E ↔ A y x

/-- A set of reals with a relational code has an official code. -/
lemma IsCodedFam.isInfBorel (hM : M ⊨ ZF) {B : M} (hB : B ⊆ (ω : M) ^ (ω : M))
    (h : IsCodedFam ({∅} : M) (fun _ x => x ∈ B)) : IsInfBorel ((ω : M) ^ (ω : M)) B := by
  obtain ⟨Q, C, N, L, ν, hQ, hG, hν, h⟩ := h
  refine isInfBorel_of_relCode hM (N := N) hQ hG (hν ∅ (by simp)) hB fun x hx => ?_
  obtain ⟨E, hE, hEB⟩ := h x hx
  exact ⟨E, hE, (hEB ∅ (by simp)).symm⟩

/-- Reindexing. -/
lemma IsCodedFam.reindex {Y Y' : M} {A A' : M → M → Prop} (h : IsCodedFam Y A) (g : M → M)
    (hg : ℒₛₑₜ-function₁ g) (hgY : ∀ y ∈ Y', g y ∈ Y)
    (hA : ∀ y ∈ Y', ∀ x ∈ (ω : M) ^ (ω : M), A' y x ↔ A (g y) x) : IsCodedFam Y' A' := by
  obtain ⟨Q, C, N, L, ν, hQ, hG, hν, h⟩ := h
  obtain ⟨ν', hν'⟩ := exists_graph' Y' (fun y => ν ‘ (g y)) (by clear * - hg; definability)
  refine ⟨Q, C, N, L, ν', hQ, hG, fun y hy => hν' y hy ▸ hν _ (hgY y hy), fun x hx => ?_⟩
  obtain ⟨E, hE, hEA⟩ := h x hx
  exact ⟨E, hE, fun y hy => by rw [hν' y hy, hA y hy x hx]; exact hEA _ (hgY y hy)⟩

lemma IsCodedFam.congr {Y : M} {A A' : M → M → Prop} (h : IsCodedFam Y A)
    (hA : ∀ y ∈ Y, ∀ x ∈ (ω : M) ^ (ω : M), A y x ↔ A' y x) : IsCodedFam Y A' :=
  h.reindex (fun y => y) (by definability) (fun _ h => h) fun y hy x hx => (hA y hy x hx).symm

/-- The family on a disjoint union. -/
def sumFam (A B : M → M → Prop) (b x : M) : Prop :=
  (kpair.π₁ b = 0 ∧ A (kpair.π₂ b) x) ∨ (kpair.π₁ b = 1 ∧ B (kpair.π₂ b) x)

@[simp] lemma sumFam_zero (A B : M → M → Prop) (a x : M) : sumFam A B ⟨0, a⟩ₖ x ↔ A a x := by
  simp [sumFam]

@[simp] lemma sumFam_one (A B : M → M → Prop) (a x : M) : sumFam A B ⟨1, a⟩ₖ x ↔ B a x := by
  simp [sumFam]

/-- The disjoint union of `X` and `Y`. -/
noncomputable def dsum (X Y : M) : M := (({0} : M) ×ˢ X) ∪ (({1} : M) ×ˢ Y)

lemma mem_dsum_zero {X Y a : M} : ⟨0, a⟩ₖ ∈ dsum X Y ↔ a ∈ X := by
  simp [dsum, mem_union_iff]

lemma mem_dsum_one {X Y a : M} : ⟨1, a⟩ₖ ∈ dsum X Y ↔ a ∈ Y := by
  simp [dsum, mem_union_iff]

lemma dsum_cases {X Y b : M} (hb : b ∈ dsum X Y) :
    (∃ a ∈ X, b = ⟨0, a⟩ₖ) ∨ ∃ a ∈ Y, b = ⟨1, a⟩ₖ := by
  rcases mem_union_iff.1 hb with h | h <;> obtain ⟨i, hi, a, ha, rfl⟩ := mem_prod_iff.1 h <;>
    obtain rfl := mem_singleton_iff.1 hi
  · exact .inl ⟨a, ha, rfl⟩
  · exact .inr ⟨a, ha, rfl⟩

lemma WO.dsum {X Y : M} (hX : WO X) (hY : WO Y) : WO (dsum X Y) := by
  have hω : WO (ω : M) := .ordinal IsOrdinal.ω
  refine .union ((hω.prod hX).mono ?_) ((hω.prod hY).mono ?_) <;>
    exact prod_subset_prod_of_subset (by simp) (subset_refl _)

/-- `⟨C', L', ν'⟩` is obtained from the code `⟨Q, C, N, L, ν⟩` by adding, for each `y ∈ Y`, a node
`⟨1, y⟩` whose children are the nodes `ν(a)` for `⟨y, a⟩ ∈ D`. -/
structure IsNorCode (X Y D Q C L ν C' L' ν' : M) : Prop where
  rel : C' ⊆ dsum Q Y ×ˢ dsum Q Y
  leaf : L' ⊆ dsum Q Y ×ˢ ((ω : M) ×ˢ (ω : M))
  old : ∀ b, ∀ s ∈ Q, ⟨b, ⟨0, s⟩ₖ⟩ₖ ∈ C' ↔ ∃ t, b = ⟨0, t⟩ₖ ∧ ⟨t, s⟩ₖ ∈ C
  new : ∀ b, ∀ y ∈ Y, ⟨b, ⟨1, y⟩ₖ⟩ₖ ∈ C' ↔ ∃ a ∈ X, b = ⟨0, ν ‘ a⟩ₖ ∧ ⟨y, a⟩ₖ ∈ D
  old_leaf : ∀ s q, ⟨⟨0, s⟩ₖ, q⟩ₖ ∈ L' ↔ ⟨s, q⟩ₖ ∈ L
  new_leaf : ∀ y q, ⟨⟨1, y⟩ₖ, q⟩ₖ ∉ L'
  old_root : ∀ a ∈ X, ν' ‘ ⟨0, a⟩ₖ = ⟨0, ν ‘ a⟩ₖ
  new_root : ∀ y ∈ Y, ν' ‘ ⟨1, y⟩ₖ = ⟨1, y⟩ₖ

lemma exists_norCode {X Y D Q C L ν : M} (hG : IsRelCode Q C L) (hν : ∀ y ∈ X, ν ‘ y ∈ Q) :
    ∃ C' L' ν' : M, IsNorCode X Y D Q C L ν C' L' ν' := by
  classical
  obtain ⟨C', hC'⟩ := separation_exists (dsum Q Y ×ˢ dsum Q Y) (fun p =>
    (∃ t s, p = ⟨⟨0, t⟩ₖ, ⟨0, s⟩ₖ⟩ₖ ∧ ⟨t, s⟩ₖ ∈ C) ∨
      ∃ a ∈ X, ∃ y, p = ⟨⟨0, ν ‘ a⟩ₖ, ⟨1, y⟩ₖ⟩ₖ ∧ ⟨y, a⟩ₖ ∈ D) (by clear * -; definability)
  obtain ⟨L', hL'⟩ := separation_exists (dsum Q Y ×ˢ ((ω : M) ×ˢ (ω : M)))
    (fun p => ∃ s q, p = ⟨⟨0, s⟩ₖ, q⟩ₖ ∧ ⟨s, q⟩ₖ ∈ L) (by clear * -; definability)
  obtain ⟨ν', hν'⟩ := exists_graph' (dsum X Y)
    (fun b => if kpair.π₁ b = 0 then ⟨0, ν ‘ (kpair.π₂ b)⟩ₖ else b) (by
      change ℒₛₑₜ-relation (fun y b : M => y = if kpair.π₁ b = 0 then ⟨0, ν ‘ (kpair.π₂ b)⟩ₖ else b)
      simp only [eq_ite_iff]
      clear * -; definability)
  refine ⟨C', L', ν', fun p hp => ((hC' p).1 hp).1, fun p hp => ((hL' p).1 hp).1,
    fun b s hs => ?_, fun b y hy => ?_, fun s q => ?_, fun y q h => ?_, fun a ha => ?_,
    fun y hy => ?_⟩
  · rw [hC', kpair_mem_iff]
    constructor
    · rintro ⟨-, ⟨t, s', h, h'⟩ | ⟨a, -, y, h, -⟩⟩
      · obtain ⟨rfl, h₁⟩ := kpair_iff.1 h
        obtain rfl := (kpair_iff.1 h₁).2
        exact ⟨t, rfl, h'⟩
      · exact absurd (kpair_iff.1 (kpair_iff.1 h).2).1 ne01
    · rintro ⟨t, rfl, h⟩
      exact ⟨⟨mem_dsum_zero.2 (kpair_mem_iff.1 (hG.rel _ h)).1, mem_dsum_zero.2 hs⟩,
        .inl ⟨t, s, rfl, h⟩⟩
  · rw [hC', kpair_mem_iff]
    constructor
    · rintro ⟨-, ⟨t, s', h, -⟩ | ⟨a, ha, y', h, h'⟩⟩
      · exact absurd (kpair_iff.1 (kpair_iff.1 h).2).1 ne10
      · obtain ⟨rfl, h₁⟩ := kpair_iff.1 h
        obtain rfl := (kpair_iff.1 h₁).2
        exact ⟨a, ha, rfl, h'⟩
    · rintro ⟨a, ha, rfl, h⟩
      exact ⟨⟨mem_dsum_zero.2 (hν a ha), mem_dsum_one.2 hy⟩, .inr ⟨a, ha, y, rfl, h⟩⟩
  · rw [hL', kpair_mem_iff]
    constructor
    · rintro ⟨-, s', q', h, h'⟩
      obtain ⟨h₁, rfl⟩ := kpair_iff.1 h
      rwa [(kpair_iff.1 h₁).2]
    · intro h
      obtain ⟨h₁, h₂⟩ := kpair_mem_iff.1 (hG.leaf _ h)
      exact ⟨⟨mem_dsum_zero.2 h₁, h₂⟩, s, q, rfl, h⟩
  · obtain ⟨-, s', q', h, -⟩ := (hL' _).1 h
    exact ne10 (kpair_iff.1 (kpair_iff.1 h).1).1
  · rw [hν' _ (mem_dsum_zero.2 ha)]; simp
  · rw [hν' _ (mem_dsum_one.2 hy)]; simp

lemma IsNorCode.isRelCode {X Y D Q C L ν C' L' ν' : M} (hG : IsRelCode Q C L)
    (hI : IsNorCode X Y D Q C L ν C' L' ν') : IsRelCode (dsum Q Y) C' L' := by
  refine ⟨hI.rel, fun S hS ⟨b₀, hb₀⟩ => ?_, hI.leaf⟩
  by_cases h0 : ∃ s, ⟨0, s⟩ₖ ∈ S
  · obtain ⟨S', hS'⟩ := separation_exists Q (fun s => ⟨0, s⟩ₖ ∈ S) (by clear * -; definability)
    obtain ⟨s₀, hs₀⟩ := h0
    obtain ⟨z, hz, hmin⟩ := hG.wf S' (fun s hs => ((hS' s).1 hs).1)
      ⟨s₀, (hS' _).2 ⟨mem_dsum_zero.1 (hS _ hs₀), hs₀⟩⟩
    obtain ⟨hzQ, hzS⟩ := (hS' z).1 hz
    refine ⟨_, hzS, fun b hb h => ?_⟩
    obtain ⟨t, rfl, ht⟩ := (hI.old b z hzQ).1 h
    exact hmin t ((hS' t).2 ⟨mem_dsum_zero.1 (hS _ hb), hb⟩) ht
  · refine ⟨b₀, hb₀, fun b hb h => ?_⟩
    rcases dsum_cases (hS b₀ hb₀) with ⟨a, -, rfl⟩ | ⟨y, hy, rfl⟩
    · exact h0 ⟨_, hb₀⟩
    · obtain ⟨a, -, rfl, -⟩ := (hI.new b y hy).1 h
      exact h0 ⟨_, hb⟩

/-- **Adding nodes**: from a coded family `A` on `X`, a wellorderable `Y` and `D ⊆ Y × X` one gets a
code for `A` together with the family of the sets `ℝ ∖ ⋃ {A a : ⟨y, a⟩ ∈ D}`, for `y ∈ Y`. -/
theorem IsCodedFam.nor {X Y : M} (D : M) {A B : M → M → Prop} (h : IsCodedFam X A) (hY : WO Y)
    (hB₀ : ∀ a ∈ X, ∀ x ∈ (ω : M) ^ (ω : M), B ⟨0, a⟩ₖ x ↔ A a x)
    (hB₁ : ∀ y ∈ Y, ∀ x ∈ (ω : M) ^ (ω : M), B ⟨1, y⟩ₖ x ↔ ¬ ∃ a ∈ X, ⟨y, a⟩ₖ ∈ D ∧ A a x) :
    IsCodedFam (dsum X Y) B := by
  obtain ⟨Q, C, N, L, ν, hQ, hG, hν, h⟩ := h
  obtain ⟨C', L', ν', hI⟩ := exists_norCode (Y := Y) (D := D) hG hν
  refine ⟨dsum Q Y, C', dsum N Y, L', ν', hQ.dsum hY, hI.isRelCode hG, fun b hb => ?_,
    fun x hx => ?_⟩
  · rcases dsum_cases hb with ⟨a, ha, rfl⟩ | ⟨y, hy, rfl⟩
    · rw [hI.old_root a ha]; exact mem_dsum_zero.2 (hν a ha)
    · rw [hI.new_root y hy]; exact mem_dsum_one.2 hy
  · obtain ⟨E, ⟨hEQ, hE⟩, hEA⟩ := h x hx
    obtain ⟨T, hT⟩ := separation_exists Y (fun y => ¬ ∃ a ∈ X, ⟨y, a⟩ₖ ∈ D ∧ ν ‘ a ∈ E)
      (by clear * -; definability)
    refine ⟨dsum E T, ⟨fun b hb => ?_, fun b hb => ?_⟩, fun b hb => ?_⟩
    · rcases dsum_cases hb with ⟨a, ha, rfl⟩ | ⟨y, hy, rfl⟩
      · exact mem_dsum_zero.2 (hEQ a ha)
      · exact mem_dsum_one.2 ((hT y).1 hy).1
    · rcases dsum_cases hb with ⟨s, hs, rfl⟩ | ⟨y, hy, rfl⟩
      · have hR : Reach C' L' x (dsum E T) ⟨0, s⟩ₖ ↔ Reach C L x E s := by
          refine or_congr ⟨?_, ?_⟩ (exists_congr fun p => and_congr_right fun _ => hI.old_leaf s p)
          · rintro ⟨b, hb, h⟩
            obtain ⟨t, rfl, ht⟩ := (hI.old b s hs).1 h
            exact ⟨t, mem_dsum_zero.1 hb, ht⟩
          · rintro ⟨t, ht, h⟩
            exact ⟨_, mem_dsum_zero.2 ht, (hI.old _ s hs).2 ⟨t, rfl, h⟩⟩
        rw [mem_dsum_zero, mem_dsum_zero, hR]; exact hE s hs
      · refine ⟨fun _ => ?_, fun h => absurd (mem_dsum_one.2 hy) h⟩
        rw [mem_dsum_one, hT, and_iff_right hy]
        refine not_congr ⟨?_, ?_⟩
        · rintro ⟨a, ha, haD, haE⟩
          exact .inl ⟨_, mem_dsum_zero.2 haE, (hI.new _ y hy).2 ⟨a, ha, rfl, haD⟩⟩
        · rintro (⟨b, hb, h⟩ | ⟨p, -, h⟩)
          · obtain ⟨a, ha, rfl, haD⟩ := (hI.new b y hy).1 h
            exact ⟨a, ha, haD, mem_dsum_zero.1 hb⟩
          · exact absurd h (hI.new_leaf y p)
    · rcases dsum_cases hb with ⟨a, ha, rfl⟩ | ⟨y, hy, rfl⟩
      · rw [hI.old_root a ha, mem_dsum_zero, hB₀ a ha x hx]; exact hEA a ha
      · rw [hI.new_root y hy, mem_dsum_one, hT, and_iff_right hy, hB₁ y hy x hx]
        refine not_congr (exists_congr fun a => and_congr_right fun ha =>
          and_congr_right fun _ => ?_)
        exact hEA a ha

/-- `IsCodedFam.nor` for a definable relation `P` in place of a set `D`. -/
lemma IsCodedFam.nor' {X Y : M} {A : M → M → Prop} (h : IsCodedFam X A) (hY : WO Y)
    (P : M → M → Prop) (hP : ℒₛₑₜ-relation P) :
    IsCodedFam (dsum X Y) (sumFam A fun y x => ¬ ∃ a ∈ X, P y a ∧ A a x) := by
  obtain ⟨D, hD⟩ := separation_exists (Y ×ˢ X) (fun p => P (kpair.π₁ p) (kpair.π₂ p))
    (by clear * - hP; definability)
  refine h.nor D hY (fun a _ x _ => sumFam_zero _ _ a x) fun y hy x _ => ?_
  rw [sumFam_one]
  refine not_congr (exists_congr fun a => and_congr_right fun ha => and_congr_left' ?_)
  rw [hD, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair, and_iff_right ⟨hy, ha⟩]

/-- Only the new nodes of `nor'`. -/
lemma IsCodedFam.new {X Y : M} {A : M → M → Prop} (h : IsCodedFam X A) (hY : WO Y)
    (P : M → M → Prop) (hP : ℒₛₑₜ-relation P) :
    IsCodedFam Y (fun y x => ¬ ∃ a ∈ X, P y a ∧ A a x) :=
  (h.nor' hY P hP).reindex (fun y => ⟨1, y⟩ₖ) (by definability) (fun _ hy => mem_dsum_one.2 hy)
    fun y _ x _ => by rw [sumFam_one]

lemma isRelTruth_definable (Q C N L : M) : ℒₛₑₜ-relation (IsRelTruth Q C N L) := by
  have : ℒₛₑₜ-relation (fun x E : M => E ⊆ Q ∧ ∀ s ∈ Q,
      (s ∈ N → (s ∈ E ↔ ¬ ((∃ t ∈ E, ⟨t, s⟩ₖ ∈ C) ∨ ∃ p ∈ x, ⟨s, p⟩ₖ ∈ L))) ∧
      (s ∉ N → (s ∈ E ↔ ((∃ t ∈ E, ⟨t, s⟩ₖ ∈ C) ∨ ∃ p ∈ x, ⟨s, p⟩ₖ ∈ L)))) := by definability
  exact this

/-- Truth sets of relational codes are unique. -/
lemma IsRelTruth.eq {Q C N L x E E' : M} (hG : IsRelCode Q C L) (h : IsRelTruth Q C N L x E)
    (h' : IsRelTruth Q C N L x E') : E = E' := by
  obtain ⟨S, hS⟩ := separation_exists Q (fun s => ¬ (s ∈ E ↔ s ∈ E')) (by clear * -; definability)
  have hemp : ∀ s, s ∉ S := by
    by_contra! hne
    obtain ⟨z, hz, hmin⟩ := hG.wf S (fun s hs => ((hS s).1 hs).1) hne
    obtain ⟨hzQ, hzE⟩ := (hS z).1 hz
    have hR : Reach C L x E z ↔ Reach C L x E' z := by
      refine or_congr (exists_congr fun t => ?_) Iff.rfl
      by_cases htz : ⟨t, z⟩ₖ ∈ C
      · have ht : t ∈ E ↔ t ∈ E' := by
          by_contra hcon
          exact hmin t ((hS t).2 ⟨(kpair_mem_iff.1 (hG.rel _ htz)).1, hcon⟩) htz
        rw [ht]
      · simp [htz]
    refine hzE ?_
    by_cases hzN : z ∈ N
    · rw [(h.2 z hzQ).1 hzN, (h'.2 z hzQ).1 hzN, hR]
    · rw [(h.2 z hzQ).2 hzN, (h'.2 z hzQ).2 hzN, hR]
  ext s
  by_cases hsQ : s ∈ Q
  · by_contra hcon; exact hemp s ((hS s).2 ⟨hsQ, hcon⟩)
  · exact ⟨fun hs => absurd (h.1 s hs) hsQ, fun hs => absurd (h'.1 s hs) hsQ⟩

/-- A coded family is a set. -/
lemma IsCodedFam.exists_set {Y : M} {A : M → M → Prop} (h : IsCodedFam Y A) :
    ∃ A' : M, ∀ y ∈ Y, ∀ x ∈ (ω : M) ^ (ω : M), ⟨y, x⟩ₖ ∈ A' ↔ A y x := by
  obtain ⟨Q, C, N, L, ν, -, hG, hν, h⟩ := h
  have hd := isRelTruth_definable Q C N L
  obtain ⟨A', hA'⟩ := separation_exists (Y ×ˢ ((ω : M) ^ (ω : M))) (fun p =>
    ∃ E, IsRelTruth Q C N L (kpair.π₂ p) E ∧ ν ‘ (kpair.π₁ p) ∈ E) (by clear * - hd; definability)
  refine ⟨A', fun y hy x hx => ?_⟩
  rw [hA', kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair, and_iff_right ⟨hy, hx⟩]
  obtain ⟨E, hE, hEA⟩ := h x hx
  rw [← hEA y hy]
  exact ⟨fun ⟨E', hE', h'⟩ => hE'.eq hG hE ▸ h', fun h' => ⟨E, hE, h'⟩⟩

/-- Preimages under the maps `x ↦ nth j x i`, all at once. -/
theorem IsCodedFam.proj {X j : M} (hj : IsCoding j) {A B : M → M → Prop} (h : IsCodedFam X A)
    (hB : ∀ i ∈ (ω : M), ∀ a ∈ X, ∀ x ∈ (ω : M) ^ (ω : M), B ⟨i, a⟩ₖ x ↔ A a (nth j x i)) :
    IsCodedFam ((ω : M) ×ˢ X) B := by
  obtain ⟨Q, C, N, L, ν, hQ, hG, hν, h⟩ := h
  obtain ⟨C', hC'⟩ := separation_exists (((ω : M) ×ˢ Q) ×ˢ ((ω : M) ×ˢ Q))
    (fun p => ∃ i t s, p = ⟨⟨i, t⟩ₖ, ⟨i, s⟩ₖ⟩ₖ ∧ ⟨t, s⟩ₖ ∈ C) (by clear * -; definability)
  obtain ⟨L', hL'⟩ := separation_exists (((ω : M) ×ˢ Q) ×ˢ ((ω : M) ×ˢ (ω : M)))
    (fun p => ∃ i s n m, p = ⟨⟨i, s⟩ₖ, ⟨(j ‘ i) ‘ n, m⟩ₖ⟩ₖ ∧ ⟨s, ⟨n, m⟩ₖ⟩ₖ ∈ L)
    (by clear * -; definability)
  obtain ⟨ν', hν'⟩ := exists_graph' ((ω : M) ×ˢ X) (fun p => ⟨kpair.π₁ p, ν ‘ (kpair.π₂ p)⟩ₖ)
    (by clear * -; definability)
  have hCi : ∀ b i s, i ∈ (ω : M) → s ∈ Q → (⟨b, ⟨i, s⟩ₖ⟩ₖ ∈ C' ↔ ∃ t, b = ⟨i, t⟩ₖ ∧ ⟨t, s⟩ₖ ∈ C) :=
    fun b i s hi hs => by
      rw [hC', kpair_mem_iff]
      constructor
      · rintro ⟨-, i', t, s', h, h'⟩
        obtain ⟨rfl, h₁⟩ := kpair_iff.1 h
        obtain ⟨rfl, rfl⟩ := kpair_iff.1 h₁
        exact ⟨t, rfl, h'⟩
      · rintro ⟨t, rfl, h⟩
        exact ⟨⟨kpair_mem_iff.2 ⟨hi, (kpair_mem_iff.1 (hG.rel _ h)).1⟩, kpair_mem_iff.2 ⟨hi, hs⟩⟩,
          i, t, s, rfl, h⟩
  have hω : WO (ω : M) := .ordinal IsOrdinal.ω
  refine ⟨(ω : M) ×ˢ Q, C', (ω : M) ×ˢ N, L', ν', hω.prod hQ, ⟨fun p hp => ((hC' p).1 hp).1, ?_,
    fun p hp => ((hL' p).1 hp).1⟩, fun b hb => ?_, fun x hx => ?_⟩
  · intro S hS ⟨b, hb⟩
    obtain ⟨i, hi, s₀, hs₀, rfl⟩ := mem_prod_iff.1 (hS b hb)
    obtain ⟨S', hS'⟩ := separation_exists Q (fun s => ⟨i, s⟩ₖ ∈ S) (by clear * -; definability)
    obtain ⟨z, hz, hmin⟩ := hG.wf S' (fun s hs => ((hS' s).1 hs).1) ⟨s₀, (hS' _).2 ⟨hs₀, hb⟩⟩
    obtain ⟨hzQ, hzS⟩ := (hS' z).1 hz
    refine ⟨_, hzS, fun b hb h => ?_⟩
    obtain ⟨t, rfl, ht⟩ := (hCi b i z hi hzQ).1 h
    exact hmin t ((hS' t).2 ⟨(kpair_mem_iff.1 (hG.rel _ ht)).1, hb⟩) ht
  · obtain ⟨i, hi, a, ha, rfl⟩ := mem_prod_iff.1 hb
    rw [hν' _ hb, kpair.π₁_kpair, kpair.π₂_kpair]; exact kpair_mem_iff.2 ⟨hi, hν a ha⟩
  · have hd := isRelTruth_definable Q C N L
    obtain ⟨E', hE'⟩ := separation_exists ((ω : M) ×ˢ Q) (fun p =>
      ∃ E, IsRelTruth Q C N L (nth j x (kpair.π₁ p)) E ∧ kpair.π₂ p ∈ E)
      (by clear * - hd; definability)
    have hEi : ∀ i ∈ (ω : M), ∃ E, IsRelTruth Q C N L (nth j x i) E ∧
        (∀ a ∈ X, ν ‘ a ∈ E ↔ A a (nth j x i)) ∧ ∀ s, ⟨i, s⟩ₖ ∈ E' ↔ s ∈ E := fun i hi => by
      obtain ⟨E, hE, hEA⟩ := h _ (nth_mem hj hx hi)
      refine ⟨E, hE, hEA, fun s => ?_⟩
      rw [hE', kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
      exact ⟨fun ⟨_, E₁, hE₁, h'⟩ => hE₁.eq hG hE ▸ h', fun h' => ⟨⟨hi, hE.1 s h'⟩, E, hE, h'⟩⟩
    refine ⟨E', ⟨fun p hp => ((hE' p).1 hp).1, fun b hb => ?_⟩, fun b hb => ?_⟩
    · obtain ⟨i, hi, s, hs, rfl⟩ := mem_prod_iff.1 hb
      obtain ⟨E, hE, -, hE'E⟩ := hEi i hi
      have hR : Reach C' L' x E' ⟨i, s⟩ₖ ↔ Reach C L (nth j x i) E s := by
        have hji := value_mem hj.1 hi
        refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
        · rintro ⟨b, hb, h⟩
          obtain ⟨t, rfl, ht⟩ := (hCi b i s hi hs).1 h
          exact ⟨t, (hE'E t).1 hb, ht⟩
        · rintro ⟨t, ht, h⟩
          exact ⟨_, (hE'E t).2 ht, (hCi _ i s hi hs).2 ⟨t, rfl, h⟩⟩
        · rintro ⟨p, hp, h⟩
          obtain ⟨-, i', s', n, m, h, h'⟩ := (hL' _).1 h
          obtain ⟨h₁, rfl⟩ := kpair_iff.1 h
          obtain ⟨rfl, rfl⟩ := kpair_iff.1 h₁
          have hn := (kpair_mem_iff.1 (kpair_mem_iff.1 (hG.leaf _ h')).2).1
          exact ⟨_, kpair_mem_compose_iff.2 ⟨_, kpair_value_mem hji hn, hp⟩, h'⟩
        · rintro ⟨p, hp, h⟩
          obtain ⟨n, hn, m, hm, rfl⟩ := mem_prod_iff.1 (kpair_mem_iff.1 (hG.leaf _ h)).2
          obtain ⟨k, hk, hkm⟩ := kpair_mem_compose_iff.1 hp
          obtain rfl := value_eq hji hk
          exact ⟨_, hkm, (hL' _).2 ⟨kpair_mem_iff.2 ⟨hb, kpair_mem_iff.2 ⟨value_mem hji hn, hm⟩⟩,
            i, s, n, m, rfl, h⟩⟩
      rw [hE'E, hR, kpair_mem_iff, and_iff_right hi]
      exact hE.2 s hs
    · obtain ⟨i, hi, a, ha, rfl⟩ := mem_prod_iff.1 hb
      obtain ⟨E, -, hEA, hE'E⟩ := hEi i hi
      rw [hν' _ hb, kpair.π₁_kpair, kpair.π₂_kpair, hE'E, hEA a ha, hB i hi a ha x hx]

/-- **The new set**: if the sequence `A` of length `θ` is coded, so is the complement of the set of
codes of pairs `⟨a, b⟩` such that the first index of `a` exists and is at most that of `b`. A real
that belongs to no `A β` counts as having first index `∞`. -/
theorem IsCodedFam.compl_pairs {θ j : M} (hj : IsCoding j) (hθ : IsOrdinal θ) {A : M → M → Prop}
    (h : IsCodedFam θ A) : IsCodedFam ({∅} : M) (fun _ z =>
      ¬ ∃ α ∈ θ, A α (nth j z 0) ∧ ∀ β ∈ α, ¬ A β (nth j z 1)) := by
  have hθw : WO θ := .ordinal hθ
  have h1w : WO ({∅} : M) := (WO.ordinal (IsOrdinal.ω (V := M))).mono fun x hx => by
    obtain rfl := mem_singleton_iff.1 hx; exact empty_mem_ω
  have h₁ := h.proj hj (B := fun b z => A (kpair.π₂ b) (nth j z (kpair.π₁ b)))
    (fun i _ a _ x _ => by simp)
  -- `⟨1, α⟩`: the first real is not in `A α`
  have h₂ := h₁.nor' hθw (fun α a => a = ⟨0, α⟩ₖ) (by definability)
  -- `⟨1, α⟩`: the first real is in `A α`, and the second is in no `A β`, `β < α`
  have h₃ := h₂.nor' hθw (fun α a => a = ⟨1, α⟩ₖ ∨ ∃ β ∈ α, a = ⟨0, ⟨1, β⟩ₖ⟩ₖ) (by definability)
  have h₄ := h₃.nor' h1w (fun _ a => kpair.π₁ a = 1) (by definability)
  refine h₄.reindex (fun _ => ⟨1, ∅⟩ₖ) (by definability)
    (fun y _ => mem_dsum_one.2 (by simp)) fun y _ z _ => ?_
  rw [sumFam_one]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨α, hα, h0, h1⟩
    refine ⟨⟨1, α⟩ₖ, mem_dsum_one.2 hα, by simp, ?_⟩
    rw [sumFam_one]
    rintro ⟨a, -, rfl | ⟨β, hβ, rfl⟩, h⟩
    · rw [sumFam_one] at h
      exact h ⟨⟨0, α⟩ₖ, by simp [hα], rfl, by simpa using h0⟩
    · rw [sumFam_zero] at h
      exact h1 β hβ (by simpa using h)
  · rintro ⟨a, ha, ha1, h⟩
    rcases dsum_cases ha with ⟨a, -, rfl⟩ | ⟨α, hα, rfl⟩
    · exact absurd ((kpair.π₁_kpair _ _).symm.trans ha1) (ne01 (M := M))
    · rw [sumFam_one] at h
      refine ⟨α, hα, ?_, fun β hβ hA => h ?_⟩
      · by_contra hcon
        refine h ⟨⟨1, α⟩ₖ, mem_dsum_one.2 hα, .inl rfl, ?_⟩
        rw [sumFam_one]
        rintro ⟨a, -, rfl, h'⟩
        exact hcon (by simpa using h')
      · have hβθ := hθ.transitive _ hα _ hβ
        refine ⟨⟨0, ⟨1, β⟩ₖ⟩ₖ, mem_dsum_zero.2 (by simp [hβθ]), .inr ⟨β, hβ, rfl⟩, ?_⟩
        rw [sumFam_zero]; simpa using hA

/-- The basic tests. -/
lemma isCodedFam_tests : IsCodedFam ((ω : M) ×ˢ (ω : M)) (fun p x => p ∈ x) := by
  have hω : WO (ω : M) := .ordinal IsOrdinal.ω
  have hid := identity_mem_function ((ω : M) ×ˢ (ω : M))
  have hv : ∀ p ∈ (ω : M) ×ˢ (ω : M), (identity ((ω : M) ×ˢ (ω : M))) ‘ p = p := fun p hp =>
    value_eq hid (kpair_mem_identity_iff.2 ⟨hp, rfl⟩)
  refine ⟨(ω : M) ×ˢ (ω : M), ∅, ∅, identity ((ω : M) ×ˢ (ω : M)), identity ((ω : M) ×ˢ (ω : M)),
    hω.prod hω, ⟨fun p hp => absurd hp not_mem_empty,
      fun S _ ⟨z, hz⟩ => ⟨z, hz, fun _ _ => not_mem_empty⟩,
    subset_prod_of_mem_function hid⟩, fun p hp => by rwa [hv p hp], fun x hx =>
    ⟨x, ⟨subset_prod_of_mem_function hx, fun p hp =>
        ⟨fun h => absurd h not_mem_empty, fun _ => ?_⟩⟩,
      fun p hp => by rw [hv p hp]⟩⟩
  constructor
  · intro h; exact .inr ⟨p, h, kpair_mem_identity_iff.2 ⟨hp, rfl⟩⟩
  · rintro (⟨_, -, h⟩ | ⟨q, hq, h⟩)
    · exact absurd h not_mem_empty
    · exact (kpair_mem_identity_iff.1 h).2 ▸ hq

/-- The code obtained from `⟨Q₂, C₂, N₂, L₂⟩` by replacing the test `p` by the node `ν₁(p)` of the
first code. -/
structure IsSubstCode (Q₁ C₁ L₁ ν₁ Q₂ C₂ L₂ C' L' : M) : Prop where
  rel : C' ⊆ dsum Q₁ Q₂ ×ˢ dsum Q₁ Q₂
  leaf : L' ⊆ dsum Q₁ Q₂ ×ˢ ((ω : M) ×ˢ (ω : M))
  fst : ∀ b, ∀ s ∈ Q₁, ⟨b, ⟨0, s⟩ₖ⟩ₖ ∈ C' ↔ ∃ t, b = ⟨0, t⟩ₖ ∧ ⟨t, s⟩ₖ ∈ C₁
  snd : ∀ b, ∀ s ∈ Q₂, ⟨b, ⟨1, s⟩ₖ⟩ₖ ∈ C' ↔ (∃ t, b = ⟨1, t⟩ₖ ∧ ⟨t, s⟩ₖ ∈ C₂) ∨
    ∃ p, b = ⟨0, ν₁ ‘ p⟩ₖ ∧ ⟨s, p⟩ₖ ∈ L₂
  fst_leaf : ∀ s q, ⟨⟨0, s⟩ₖ, q⟩ₖ ∈ L' ↔ ⟨s, q⟩ₖ ∈ L₁
  snd_leaf : ∀ s q, ⟨⟨1, s⟩ₖ, q⟩ₖ ∉ L'

lemma exists_substCode {Q₁ C₁ L₁ ν₁ Q₂ C₂ L₂ : M} (h₁ : IsRelCode Q₁ C₁ L₁)
    (h₂ : IsRelCode Q₂ C₂ L₂)
    (hν : ∀ p ∈ (ω : M) ×ˢ (ω : M), ν₁ ‘ p ∈ Q₁) :
    ∃ C' L' : M, IsSubstCode Q₁ C₁ L₁ ν₁ Q₂ C₂ L₂ C' L' := by
  obtain ⟨C', hC'⟩ := separation_exists (dsum Q₁ Q₂ ×ˢ dsum Q₁ Q₂) (fun p =>
    (∃ t s, p = ⟨⟨0, t⟩ₖ, ⟨0, s⟩ₖ⟩ₖ ∧ ⟨t, s⟩ₖ ∈ C₁) ∨
      (∃ t s, p = ⟨⟨1, t⟩ₖ, ⟨1, s⟩ₖ⟩ₖ ∧ ⟨t, s⟩ₖ ∈ C₂) ∨
      ∃ q s, p = ⟨⟨0, ν₁ ‘ q⟩ₖ, ⟨1, s⟩ₖ⟩ₖ ∧ ⟨s, q⟩ₖ ∈ L₂) (by
        clear * -; refine .or ?_ (.or ?_ ?_) <;> definability)
  obtain ⟨L', hL'⟩ := separation_exists (dsum Q₁ Q₂ ×ˢ ((ω : M) ×ˢ (ω : M)))
    (fun p => ∃ s q, p = ⟨⟨0, s⟩ₖ, q⟩ₖ ∧ ⟨s, q⟩ₖ ∈ L₁) (by clear * -; definability)
  refine ⟨C', L', fun p hp => ((hC' p).1 hp).1, fun p hp => ((hL' p).1 hp).1,
    fun b s hs => ?_, fun b s hs => ?_, fun s q => ?_, fun y q h => ?_⟩
  · rw [hC', kpair_mem_iff]
    constructor
    · rintro ⟨-, ⟨t, s', h, h'⟩ | ⟨t, s', h, -⟩ | ⟨q, s', h, -⟩⟩
      · obtain ⟨rfl, h₁⟩ := kpair_iff.1 h
        obtain rfl := (kpair_iff.1 h₁).2
        exact ⟨t, rfl, h'⟩
      · exact absurd (kpair_iff.1 (kpair_iff.1 h).2).1 ne01
      · exact absurd (kpair_iff.1 (kpair_iff.1 h).2).1 ne01
    · rintro ⟨t, rfl, h⟩
      exact ⟨⟨mem_dsum_zero.2 (kpair_mem_iff.1 (h₁.rel _ h)).1, mem_dsum_zero.2 hs⟩,
        .inl ⟨t, s, rfl, h⟩⟩
  · rw [hC', kpair_mem_iff]
    constructor
    · rintro ⟨-, ⟨t, s', h, -⟩ | ⟨t, s', h, h'⟩ | ⟨q, s', h, h'⟩⟩
      · exact absurd (kpair_iff.1 (kpair_iff.1 h).2).1 ne10
      · obtain ⟨rfl, h₁⟩ := kpair_iff.1 h
        obtain rfl := (kpair_iff.1 h₁).2
        exact .inl ⟨t, rfl, h'⟩
      · obtain ⟨rfl, h₁⟩ := kpair_iff.1 h
        obtain rfl := (kpair_iff.1 h₁).2
        exact .inr ⟨q, rfl, h'⟩
    · rintro (⟨t, rfl, h⟩ | ⟨q, rfl, h⟩)
      · exact ⟨⟨mem_dsum_one.2 (kpair_mem_iff.1 (h₂.rel _ h)).1, mem_dsum_one.2 hs⟩,
          .inr (.inl ⟨t, s, rfl, h⟩)⟩
      · exact ⟨⟨mem_dsum_zero.2 (hν q (kpair_mem_iff.1 (h₂.leaf _ h)).2), mem_dsum_one.2 hs⟩,
          .inr (.inr ⟨q, s, rfl, h⟩)⟩
  · rw [hL', kpair_mem_iff]
    constructor
    · rintro ⟨-, s', q', h, h'⟩
      obtain ⟨h₁, rfl⟩ := kpair_iff.1 h
      rwa [(kpair_iff.1 h₁).2]
    · intro h
      obtain ⟨h₁, h₂⟩ := kpair_mem_iff.1 (h₁.leaf _ h)
      exact ⟨⟨mem_dsum_zero.2 h₁, h₂⟩, s, q, rfl, h⟩
  · obtain ⟨-, s', q', h, -⟩ := (hL' _).1 h
    exact ne10 (kpair_iff.1 (kpair_iff.1 h).1).1

lemma IsSubstCode.isRelCode {Q₁ C₁ L₁ ν₁ Q₂ C₂ L₂ C' L' : M} (h₁ : IsRelCode Q₁ C₁ L₁)
    (h₂ : IsRelCode Q₂ C₂ L₂) (hI : IsSubstCode Q₁ C₁ L₁ ν₁ Q₂ C₂ L₂ C' L') :
    IsRelCode (dsum Q₁ Q₂) C' L' := by
  refine ⟨hI.rel, fun S hS ⟨b₀, hb₀⟩ => ?_, hI.leaf⟩
  by_cases h0 : ∃ s, ⟨0, s⟩ₖ ∈ S
  · obtain ⟨S', hS'⟩ := separation_exists Q₁ (fun s => ⟨0, s⟩ₖ ∈ S) (by clear * -; definability)
    obtain ⟨s₀, hs₀⟩ := h0
    obtain ⟨z, hz, hmin⟩ := h₁.wf S' (fun s hs => ((hS' s).1 hs).1)
      ⟨s₀, (hS' _).2 ⟨mem_dsum_zero.1 (hS _ hs₀), hs₀⟩⟩
    obtain ⟨hzQ, hzS⟩ := (hS' z).1 hz
    refine ⟨_, hzS, fun b hb h => ?_⟩
    obtain ⟨t, rfl, ht⟩ := (hI.fst b z hzQ).1 h
    exact hmin t ((hS' t).2 ⟨mem_dsum_zero.1 (hS _ hb), hb⟩) ht
  · obtain ⟨S', hS'⟩ := separation_exists Q₂ (fun s => ⟨1, s⟩ₖ ∈ S) (by clear * -; definability)
    have hex : ∃ s, s ∈ S' := by
      rcases dsum_cases (hS b₀ hb₀) with ⟨a, -, rfl⟩ | ⟨a, ha, rfl⟩
      · exact absurd ⟨_, hb₀⟩ h0
      · exact ⟨a, (hS' a).2 ⟨ha, hb₀⟩⟩
    obtain ⟨z, hz, hmin⟩ := h₂.wf S' (fun s hs => ((hS' s).1 hs).1) hex
    obtain ⟨hzQ, hzS⟩ := (hS' z).1 hz
    refine ⟨_, hzS, fun b hb h => ?_⟩
    rcases (hI.snd b z hzQ).1 h with ⟨t, rfl, ht⟩ | ⟨p, rfl, -⟩
    · exact hmin t ((hS' t).2 ⟨mem_dsum_one.1 (hS _ hb), hb⟩) ht
    · exact h0 ⟨_, hb⟩

/-- **Substitution**: if the sets `{x : p ∈ F(x)}` for `p ∈ ω × ω` are coded, then the preimages of
a coded family under `F` are coded. -/
theorem IsCodedFam.subst {X : M} {U A : M → M → Prop} (hU : IsCodedFam ((ω : M) ×ˢ (ω : M)) U)
    (hA : IsCodedFam X A) (F : M → M) (hF : ∀ x ∈ (ω : M) ^ (ω : M), F x ∈ (ω : M) ^ (ω : M) ∧
      ∀ p ∈ (ω : M) ×ˢ (ω : M), U p x ↔ p ∈ F x) : IsCodedFam X (fun a x => A a (F x)) := by
  obtain ⟨Q₁, C₁, N₁, L₁, ν₁, hQ₁, hG₁, hν₁, h₁⟩ := hU
  obtain ⟨Q₂, C₂, N₂, L₂, ν₂, hQ₂, hG₂, hν₂, h₂⟩ := hA
  obtain ⟨C', L', hI⟩ := exists_substCode hG₁ hG₂ hν₁
  obtain ⟨ν', hν'⟩ := exists_graph' X (fun a => ⟨1, ν₂ ‘ a⟩ₖ) (by clear * -; definability)
  refine ⟨dsum Q₁ Q₂, C', dsum N₁ N₂, L', ν', hQ₁.dsum hQ₂, hI.isRelCode hG₁ hG₂, fun a ha => ?_,
    fun x hx => ?_⟩
  · rw [hν' a ha]; exact mem_dsum_one.2 (hν₂ a ha)
  obtain ⟨hFx, hUF⟩ := hF x hx
  obtain ⟨E₁, ⟨hEQ₁, hE₁⟩, hEA₁⟩ := h₁ x hx
  obtain ⟨E₂, ⟨hEQ₂, hE₂⟩, hEA₂⟩ := h₂ _ hFx
  refine ⟨dsum E₁ E₂, ⟨fun b hb => ?_, fun b hb => ?_⟩, fun a ha => ?_⟩
  · rcases dsum_cases hb with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · exact mem_dsum_zero.2 (hEQ₁ a ha)
    · exact mem_dsum_one.2 (hEQ₂ a ha)
  · rcases dsum_cases hb with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · have hR : Reach C' L' x (dsum E₁ E₂) ⟨0, s⟩ₖ ↔ Reach C₁ L₁ x E₁ s := by
        refine or_congr ⟨?_, ?_⟩ (exists_congr fun p => and_congr_right fun _ => hI.fst_leaf s p)
        · rintro ⟨b, hb, h⟩
          obtain ⟨t, rfl, ht⟩ := (hI.fst b s hs).1 h
          exact ⟨t, mem_dsum_zero.1 hb, ht⟩
        · rintro ⟨t, ht, h⟩
          exact ⟨_, mem_dsum_zero.2 ht, (hI.fst _ s hs).2 ⟨t, rfl, h⟩⟩
      rw [mem_dsum_zero, mem_dsum_zero, hR]; exact hE₁ s hs
    · have hR : Reach C' L' x (dsum E₁ E₂) ⟨1, s⟩ₖ ↔ Reach C₂ L₂ (F x) E₂ s := by
        constructor
        · rintro (⟨b, hb, h⟩ | ⟨p, -, h⟩)
          · rcases (hI.snd b s hs).1 h with ⟨t, rfl, ht⟩ | ⟨p, rfl, hp⟩
            · exact .inl ⟨t, mem_dsum_one.1 hb, ht⟩
            · have hpω := (kpair_mem_iff.1 (hG₂.leaf _ hp)).2
              exact .inr ⟨p, (hUF p hpω).1 ((hEA₁ p hpω).1 (mem_dsum_zero.1 hb)), hp⟩
          · exact absurd h (hI.snd_leaf s p)
        · rintro (⟨t, ht, h⟩ | ⟨p, hp, h⟩)
          · exact .inl ⟨_, mem_dsum_one.2 ht, (hI.snd _ s hs).2 (.inl ⟨t, rfl, h⟩)⟩
          · have hpω := (kpair_mem_iff.1 (hG₂.leaf _ h)).2
            exact .inl ⟨_, mem_dsum_zero.2 ((hEA₁ p hpω).2 ((hUF p hpω).2 hp)),
              (hI.snd _ s hs).2 (.inr ⟨p, rfl, h⟩)⟩
      rw [mem_dsum_one, mem_dsum_one, hR]; exact hE₂ s hs
  · rw [hν' a ha, mem_dsum_one]; exact hEA₂ a ha

/-- **Preimages under continuous functions.** -/
theorem IsCodedFam.preimage {X f : M} {A : M → M → Prop} (hA : IsCodedFam X A)
    (hf : f ∈ ((ω : M) ^ (ω : M)) ^ ((ω : M) ^ (ω : M))) (hc : Cont f) :
    IsCodedFam X (fun a x => A a (f ‘ x)) := by
  have hω : WO (ω : M) := .ordinal IsOrdinal.ω
  obtain ⟨S, hS⟩ := exists_modulus f
  -- `p ∉ x`; `u ⊆ x`; `p ∉ f(x)`; `p ∈ f(x)`
  have h₁ := isCodedFam_tests (M := M).new (hω.prod hω) (fun p q => q = p) (by definability)
  have h₂ := h₁.new hω.finSeq (fun u p => p ∈ u) (by definability)
  have h₃ := h₂.new (hω.prod hω) (fun p u => ⟨u, p⟩ₖ ∈ S) (by clear * -; definability)
  have h₄ := h₃.new (hω.prod hω) (fun p q => q = p) (by definability)
  refine h₄.subst hA (fun x => f ‘ x) fun x hx => ⟨value_mem hf hx, fun p hp => ?_⟩
  have hfx := value_mem hf hx
  have e₂ : ∀ u ∈ finSeq (ω : M), (¬ ∃ a ∈ (ω : M) ×ˢ (ω : M), a ∈ u ∧
      ¬ ∃ b ∈ (ω : M) ×ˢ (ω : M), b = a ∧ b ∈ x) ↔ u ⊆ x := fun u hu => by
    obtain ⟨n, hn, hu⟩ := mem_finSeq_iff.1 hu
    constructor
    · intro h q hq
      by_contra hcon
      have hqω := prod_subset_prod_of_subset (subset_omega_of_mem n hn) (subset_refl _) q
        (subset_prod_of_mem_function hu q hq)
      exact h ⟨q, hqω, hq, fun ⟨b, _, hb, hbx⟩ => hcon (hb ▸ hbx)⟩
    · rintro h ⟨q, hqω, hq, h'⟩
      exact h' ⟨q, hqω, rfl, h q hq⟩
  constructor
  · intro h
    by_contra hcon
    refine h ⟨p, hp, rfl, ?_⟩
    rintro ⟨u, hu, hup, h'⟩
    have hux := (e₂ u hu).1 h'
    obtain ⟨-, u', n, m, h₁, h₂⟩ := (hS _).1 hup
    obtain ⟨rfl, rfl⟩ := kpair_iff.1 h₁
    have hn := (kpair_mem_iff.1 hp).1
    refine hcon (h₂ x hx ?_ ▸ kpair_value_mem hfx hn)
    obtain ⟨k, hk, huk⟩ := mem_finSeq_iff.1 hu
    rw [domain_eq_of_mem_function huk]
    refine (function_eq_of_subset huk (restrict_mem_function hx hk) fun q hq => ?_).symm
    obtain ⟨i, hi, y, -, rfl⟩ := mem_prod_iff.1 (subset_prod_of_mem_function huk q hq)
    exact kpair_mem_restrict_iff.2 ⟨hux _ hq, hi⟩
  · rintro h ⟨q, -, rfl, h'⟩
    obtain ⟨n, hn, m, hm, rfl⟩ := mem_prod_iff.1 hp
    obtain ⟨k, hk, hkS⟩ := (forces_modulus_iff hf hc hS hx hfx).2 rfl n hn
    rw [value_eq hfx h] at hkS
    have hu := restrict_mem_finSeq hx hk
    exact h' ⟨_, hu, hkS, (e₂ _ hu).2 (restrict_subset _ _)⟩

end ADPlus
