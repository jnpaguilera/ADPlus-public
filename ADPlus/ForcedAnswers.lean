import ADPlus.DefinableChoice

/-!
# Truth of the answer of a strategy at generic reals

A *family* in the sense of `IsFam q V` is a function `V ∈ OD q` that assigns to each finite sequence
a member of `IB q (ω ^ ω)`. A real `y` is `u`-generic (`UGen q u y`) if it meets every dense set of
finite sequences of the form `{s : u ∈ V(s)}`. Let `ans c j u y` be the answer of player II to the
play `u ⊕ y`, by the strategy coded by `u`. For every `W ∈ IB q (ω ^ ω)` there are two families that
decide `ans c j u y ∈ W` for all `u` and all `u`-generic `y` (`exists_ansDec`).
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Families -/

/-- `V` is a function in `OD q` with `V(s) ∈ IB q (ω ^ ω)` for all finite sequences `s`. -/
def IsFam (q V : M) : Prop := V ∈ OD q ∧ ∀ s ∈ finSeq (ω : M), V ‘ s ∈ IB q ((ω : M) ^ (ω : M))

instance IsFam.kdefinable {K : Set M} : KDef₂ K (IsFam : M → M → Prop) := by
  unfold IsFam; kdefinability

/-- A definable family of subsets of a member of `OD p`. -/
lemma OD.exists_family {p X A : M} (hX : X ∈ OD p) (hA : A ∈ OD p) (P : M → M → Prop)
    (hP : KDef₂ (OD p) P) : ∃ V ∈ OD p, ∀ s ∈ X, ∀ u, u ∈ V ‘ s ↔ u ∈ A ∧ P u s := by
  have hPd : ℒₛₑₜ-relation P := KDef.definable hP
  let G : M → M := fun s => the fun a => ∀ u, u ∈ a ↔ u ∈ A ∧ P u s
  have hG : KFun₁ (OD p) G := KFun.the (P := fun v a => ∀ u, u ∈ a ↔ u ∈ A ∧ P u (v 0)) (by
    have : KElem (OD p) A := .of_mem hA
    clear * - this hP; kdefinability)
  obtain ⟨V, hV, hVv, -⟩ := (OD.isDefClosed p).exists_graph_mem hX G hG
  refine ⟨V, hV, fun s hs => ?_⟩
  obtain ⟨a, ha⟩ := separation_exists A (fun u => P u s) (by clear * - hPd; definability)
  have : G s = a := the_eq ha fun z hz => by ext u; rw [hz, ha]
  rw [hVv s hs, this]; exact ha

/-- The union of a family of members of `IB p X`, indexed by a member of `OD p`. -/
lemma IB.iUnion {p X I V D : M} (hX : X ∈ OD p) (hI : I ∈ OD p) (hV : V ∈ OD p)
    (h : ∀ i ∈ I, V ‘ i ∈ IB p X) (hD : ∀ u, u ∈ D ↔ ∃ i ∈ I, u ∈ V ‘ i) : D ∈ IB p X := by
  obtain ⟨E, hE, hEm⟩ := (OD.isDefClosed p).sep_mem (A := ℘ X) 
    (P := fun A => ∃ i ∈ I, A = V ‘ i) (by
    have h₁ : KElem (OD p) I := .of_mem hI
    have h₂ : KElem (OD p) V := .of_mem hV
    clear * - h₁ h₂; kdefinability) (OD.fun₁ power inferInstance hX)
  have : D = ⋃ˢ E := by
    ext u
    rw [hD, mem_sUnion_iff]
    constructor
    · rintro ⟨i, hi, hu⟩
      exact ⟨_, (hEm _).2 ⟨mem_power_iff.2 (IB.sub (h i hi)), i, hi, rfl⟩, hu⟩
    · rintro ⟨A, hA, hu⟩
      obtain ⟨-, i, hi, rfl⟩ := (hEm A).1 hA
      exact ⟨i, hi, hu⟩
  rw [this]
  refine IB.sUnion hX hE fun A hA => ?_
  obtain ⟨-, i, hi, rfl⟩ := (hEm A).1 hA
  exact h i hi

/-! ### Joint continuity -/

/-- The answer of player II to the play `u ⊕ y`, by the strategy coded by `u`. -/
noncomputable def ans (c j u y : M) : M := LII c u (rpair j u y)

lemma ans_mem {c j u y : M} (hc : c ∈ (ω : M) ^ finSeq (ω : M)) (hj : IsCoding j)
    (hu : u ∈ (ω : M) ^ (ω : M)) (hy : y ∈ (ω : M) ^ (ω : M)) : ans c j u y ∈ (ω : M) ^ (ω : M) :=
  LII_mem hc hu (rpair_mem hj hu hy)

lemma restrict_of_subset {a b k l : M} (h : a ↾ l = b ↾ l) (hkl : k ⊆ l) : a ↾ k = b ↾ k := by
  rw [← restrict_restrict_of_subset hkl, h, restrict_restrict_of_subset hkl]

/-- Finitely many digits of `a ⊕ b` depend on finitely many digits of `a` and `b`. -/
lemma rpair_finite {j a b : M} (hj : IsCoding j) (ha : a ∈ (ω : M) ^ (ω : M))
    (hb : b ∈ (ω : M) ^ (ω : M)) : ∀ n ∈ (ω : M), ∃ k ∈ (ω : M), ∀ a' ∈ (ω : M) ^ (ω : M),
      ∀ b' ∈ (ω : M) ^ (ω : M), a' ↾ k = a ↾ k → b' ↾ k = b ↾ k →
        ∀ m ∈ n, (rpair j a' b') ‘ m = (rpair j a b) ‘ m := by
  have hdig : ∀ m ∈ (ω : M), ∃ k ∈ (ω : M), ∀ a' ∈ (ω : M) ^ (ω : M), ∀ b' ∈ (ω : M) ^ (ω : M),
      a' ↾ k = a ↾ k → b' ↾ k = b ↾ k → (rpair j a' b') ‘ m = (rpair j a b) ‘ m := fun m hm => by
    by_cases h₀ : ∃ k ∈ (ω : M), m = (j ‘ 0) ‘ k
    · obtain ⟨k, hk, rfl⟩ := h₀
      exact ⟨succ k, ω_succ_closed hk, fun a' ha' b' hb' h _ => by
        rw [rpair_digit₀ hj ha' hb' hk, rpair_digit₀ hj ha hb hk]
        exact agree_of_restrict_eq ha' ha (ω_succ_closed hk) h (mem_succ_self k)⟩
    by_cases h₁ : ∃ k ∈ (ω : M), m = (j ‘ 1) ‘ k
    · obtain ⟨k, hk, rfl⟩ := h₁
      exact ⟨succ k, ω_succ_closed hk, fun a' ha' b' hb' _ h => by
        rw [rpair_digit₁ hj ha' hb' hk, rpair_digit₁ hj ha hb hk]
        exact agree_of_restrict_eq hb' hb (ω_succ_closed hk) h (mem_succ_self k)⟩
    · have hn : ∀ k ∈ (ω : M), m ≠ (j ‘ 0) ‘ k ∧ m ≠ (j ‘ 1) ‘ k := fun k hk =>
        ⟨fun h => h₀ ⟨k, hk, h⟩, fun h => h₁ ⟨k, hk, h⟩⟩
      exact ⟨0, zero_mem_ω, fun a' ha' b' hb' _ _ => by
        rw [rpair_digit₂ hj ha' hb' hm hn, rpair_digit₂ hj ha hb hm hn]⟩
  apply naturalNumber_induction
  · clear * -; definability
  · exact ⟨0, zero_mem_ω, fun _ _ _ _ _ _ m hm => absurd hm not_mem_empty⟩
  · rintro n hn ⟨k, hk, h⟩
    obtain ⟨k', hk', h'⟩ := hdig n hn
    obtain ⟨l, hl, h₁, h₂⟩ := exists_nat_max hk hk'
    refine ⟨l, hl, fun a' ha' b' hb' ea eb m hm => ?_⟩
    rcases mem_succ_iff.1 hm with rfl | hm
    · exact h' a' ha' b' hb' (restrict_of_subset ea h₂) (restrict_of_subset eb h₂)
    · exact h a' ha' b' hb' (restrict_of_subset ea h₁) (restrict_of_subset eb h₁) m hm

/-- Each digit of the answer depends on finitely many digits of `u` and `y`. -/
lemma ans_cont {c j u y n : M} (hc : c ∈ (ω : M) ^ finSeq (ω : M)) (hj : IsCoding j)
    (hu : u ∈ (ω : M) ^ (ω : M)) (hy : y ∈ (ω : M) ^ (ω : M)) (hn : n ∈ (ω : M)) :
    ∃ k ∈ (ω : M), ∀ u' ∈ (ω : M) ^ (ω : M), ∀ y' ∈ (ω : M) ^ (ω : M), u' ↾ k = u ↾ k →
      y' ↾ k = y ↾ k → (ans c j u' y') ‘ n = (ans c j u y) ‘ n := by
  have hn' := ω_succ_closed hn
  have hr := rpair_mem hj hu hy
  obtain ⟨k, hk, h⟩ := rpair_finite hj hu hy _ hn'
  have he := value_mem hc (restrict_mem_finSeq hr hn')
  obtain ⟨l, hl, h₁, h₂⟩ := exists_nat_max hk (ω_succ_closed he)
  refine ⟨l, hl, fun u' hu' y' hy' eu ey => ?_⟩
  have hr' := rpair_mem hj hu' hy'
  have h₃ : (rpair j u' y') ↾ (succ n) = (rpair j u y) ↾ (succ n) :=
    restrict_eq_of_agree hr' hr hn' (h u' hu' y' hy' (restrict_of_subset eu h₁)
      (restrict_of_subset ey h₁))
  rw [ans, ans, LII_digit (LII_mem hc hu' hr') hn, LII_digit (LII_mem hc hu hr) hn, h₃]
  exact agree_of_restrict_eq hu' hu hl eu (h₂ _ (mem_succ_self _))

/-! ### Genericity and decision -/

/-- `y` meets every dense set `{s : u ∈ V(s)}`, where `V` is a family. -/
def UGen (q u y : M) : Prop := y ∈ (ω : M) ^ (ω : M) ∧ ∀ V, IsFam q V →
  (∀ s ∈ finSeq (ω : M), ∃ t ∈ finSeq (ω : M), s ⊆ t ∧ u ∈ V ‘ t) → ∃ k ∈ (ω : M), u ∈ V ‘ (y ↾ k)

instance UGen.kdefinable {K : Set M} : KDef₃ K (UGen : M → M → M → Prop) := by
  unfold UGen; kdefinability

/-- The families `π₁ G` and `π₂ G` decide `ans c j u y ∈ W` for all `u`-generic `y`. -/
structure AnsDec (q c j W G : M) : Prop where
  fam₁ : IsFam q (kpair.π₁ G)
  fam₂ : IsFam q (kpair.π₂ G)
  mono₁ : ∀ s ∈ finSeq (ω : M), ∀ t ∈ finSeq (ω : M), s ⊆ t →
    (kpair.π₁ G) ‘ s ⊆ ((kpair.π₁ G) ‘ t)
  mono₂ : ∀ s ∈ finSeq (ω : M), ∀ t ∈ finSeq (ω : M), s ⊆ t →
    (kpair.π₂ G) ‘ s ⊆ ((kpair.π₂ G) ‘ t)
  dense : ∀ u ∈ (ω : M) ^ (ω : M), ∀ s ∈ finSeq (ω : M), ∃ t ∈ finSeq (ω : M), s ⊆ t ∧
    (u ∈ (kpair.π₁ G) ‘ t ∨ u ∈ (kpair.π₂ G) ‘ t)
  sound₁ : ∀ u ∈ (ω : M) ^ (ω : M), ∀ y, UGen q u y → ∀ k ∈ (ω : M),
    u ∈ (kpair.π₁ G) ‘ (y ↾ k) → ans c j u y ∈ W
  sound₂ : ∀ u ∈ (ω : M) ^ (ω : M), ∀ y, UGen q u y → ∀ k ∈ (ω : M),
    u ∈ (kpair.π₂ G) ‘ (y ↾ k) → ans c j u y ∉ W

instance ans.kdefinable {K : Set M} : KFun₄ K (ans : M → M → M → M → M) := by
  unfold ans; kdefinability

/-- The family `V` is increasing. -/
def MonoFam (V : M) : Prop := ∀ s ∈ finSeq (ω : M), ∀ t ∈ finSeq (ω : M), s ⊆ t → V ‘ s ⊆ (V ‘ t)

instance MonoFam.kdefinable {K : Set M} : KDef₁ K (MonoFam : M → Prop) := by
  unfold MonoFam; kdefinability

def DenseFams (V V' : M) : Prop := ∀ u ∈ (ω : M) ^ (ω : M), ∀ s ∈ finSeq (ω : M),
  ∃ t ∈ finSeq (ω : M), s ⊆ t ∧ (u ∈ V ‘ t ∨ u ∈ V' ‘ t)

instance DenseFams.kdefinable {K : Set M} : KDef₂ K (DenseFams : M → M → Prop) := by
  unfold DenseFams; kdefinability

def Forces₁ (q c j W V : M) : Prop := ∀ u ∈ (ω : M) ^ (ω : M), ∀ y, UGen q u y → ∀ k ∈ (ω : M),
  u ∈ V ‘ (y ↾ k) → ans c j u y ∈ W

def Forces₂ (q c j W V : M) : Prop := ∀ u ∈ (ω : M) ^ (ω : M), ∀ y, UGen q u y → ∀ k ∈ (ω : M),
  u ∈ V ‘ (y ↾ k) → ans c j u y ∉ W

lemma Forces₁.kdef {K : Set M} {q c j : M} (hq : KElem K q) (hc : KElem K c) (hj : KElem K j) :
    KDef₂ K (Forces₁ q c j) := by unfold Forces₁; kdefinability

lemma Forces₂.kdef {K : Set M} {q c j : M} (hq : KElem K q) (hc : KElem K c) (hj : KElem K j) :
    KDef₂ K (Forces₂ q c j) := by unfold Forces₂; kdefinability

lemma ansDec_iff {q c j W G : M} : AnsDec q c j W G ↔
    ((IsFam q (kpair.π₁ G) ∧ IsFam q (kpair.π₂ G)) ∧ MonoFam (kpair.π₁ G) ∧ MonoFam (kpair.π₂ G)) ∧
      DenseFams (kpair.π₁ G) (kpair.π₂ G) ∧ Forces₁ q c j W (kpair.π₁ G) ∧
        Forces₂ q c j W (kpair.π₂ G) :=
  ⟨fun h => ⟨⟨⟨h.fam₁, h.fam₂⟩, h.mono₁, h.mono₂⟩, h.dense, h.sound₁, h.sound₂⟩,
    fun h => ⟨h.1.1.1, h.1.1.2, h.1.2.1, h.1.2.2, h.2.1, h.2.2.1, h.2.2.2⟩⟩

lemma AnsDec.kdef {K : Set M} {q c j : M} (hq : KElem K q) (hc : KElem K c) (hj : KElem K j) :
    KDef₂ K (AnsDec q c j) := by
  have h₁ := Forces₁.kdef hq hc hj
  have h₂ := Forces₂.kdef hq hc hj
  have : KDef₂ K (fun W G => ((IsFam q (kpair.π₁ G) ∧ IsFam q (kpair.π₂ G)) ∧
      MonoFam (kpair.π₁ G) ∧ MonoFam (kpair.π₂ G)) ∧ DenseFams (kpair.π₁ G) (kpair.π₂ G) ∧
        Forces₁ q c j W (kpair.π₁ G) ∧ Forces₂ q c j W (kpair.π₂ G)) := by
    refine .and (by kdefinability) (.and (by kdefinability) (.and ?_ ?_))
    · generalize Forces₁ q c j = P at h₁ ⊢; kdefinability
    · generalize Forces₂ q c j = P at h₂ ⊢; kdefinability
  exact this.of_iff fun v => ansDec_iff

/-- A generic real meets one of the two families. -/
lemma AnsDec.meets {q c j W G u y : M} (h : AnsDec q c j W G) (hu : u ∈ (ω : M) ^ (ω : M))
    (hy : UGen q u y) : ∃ k ∈ (ω : M), u ∈ (kpair.π₁ G) ‘ (y ↾ k) ∨ u ∈ (kpair.π₂ G) ‘ (y ↾ k) := by
  have h₁ := h.fam₁; have h₂ := h.fam₂
  obtain ⟨V, hV, hVm⟩ := OD.exists_family (OD.seqs q) (reals_mem_OD q)
    (fun u s => u ∈ (kpair.π₁ G) ‘ s ∨ u ∈ (kpair.π₂ G) ‘ s) (by
      have h₁ : KElem (OD q) (kpair.π₁ G) := .of_mem h₁.1
      have h₂ : KElem (OD q) (kpair.π₂ G) := .of_mem h₂.1
      generalize kpair.π₁ G = A at h₁ ⊢; generalize kpair.π₂ G = B at h₂ ⊢
      clear * - h₁ h₂; kdefinability)
  have hVe : ∀ s ∈ finSeq (ω : M), V ‘ s = (kpair.π₁ G) ‘ s ∪ (kpair.π₂ G) ‘ s := fun s hs => by
    ext u
    rw [hVm s hs, mem_union_iff]
    exact and_iff_right_of_imp fun h => h.elim (IB.sub (h₁.2 s hs) u) (IB.sub (h₂.2 s hs) u)
  obtain ⟨k, hk, h'⟩ := hy.2 V ⟨hV, fun s hs => by
      rw [hVe s hs]; exact IB.union (reals_mem_OD q) (h₁.2 s hs) (h₂.2 s hs)⟩ fun s hs => by
    obtain ⟨t, ht, hst, h'⟩ := h.dense u hu s hs
    exact ⟨t, ht, hst, (hVm t ht u).2 ⟨hu, h'⟩⟩
  exact ⟨k, hk, ((hVm _ (restrict_mem_finSeq hy.1 hk) u).1 h').2⟩

end ADPlus
