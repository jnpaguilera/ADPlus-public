import ADPlus.Positions
import ADPlus.Uniformization
import ADPlus.Degrees

/-!
# Uniform choice of dense sets

A real `w` codes a relation on `ω` and, for each index `i`, a set of digit decisions `(n, m)`. A
sequence `r` of indices leads to a descending sequence of indices (`acc`) and to the set
`wGen j w r` of all digits decided along it. For a set `A` of reals the property of Baire gives, for
every `w`, countably many dense sets `D_n` of finite sequences and a set `T` of finite sequences
such that for all `r` that meet the `D_n`: `wGen j w r ∈ A` iff some member of `T` is an initial
segment of `r` (`exists_decisionCode`). Uniformization gives a function `f` that chooses codes of
such sets for all `w` (`exists_unifCode`). This is the only use of Uniformization in the proof that
all sets of reals are `∞`-Borel. -/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The characteristic function of `S ⊆ ω`. -/
noncomputable def charReal (S : M) : M := {z ∈ (ω : M) ×ˢ (ω : M) ;
  (kpair.π₁ z ∈ S ∧ kpair.π₂ z = 1) ∨ (kpair.π₁ z ∉ S ∧ kpair.π₂ z = 0)}

lemma mem_charReal_iff {S z : M} : z ∈ charReal S ↔ z ∈ (ω : M) ×ˢ (ω : M) ∧
    ((kpair.π₁ z ∈ S ∧ kpair.π₂ z = 1) ∨ (kpair.π₁ z ∉ S ∧ kpair.π₂ z = 0)) := by simp [charReal]

instance charReal.kdefinable {K : Set M} : KFun₁ K (charReal : M → M) := by
  have h0 : KElem K (0 : M) := num_kelem 0
  have h1 : KElem K (1 : M) := by rw [one_eq_succ_zero]; exact num_kelem 1
  have : KDef₂ K (fun a S : M => ∀ z, z ∈ a ↔ z ∈ (ω : M) ×ˢ (ω : M) ∧
      ((kpair.π₁ z ∈ S ∧ kpair.π₂ z = 1) ∨ (kpair.π₁ z ∉ S ∧ kpair.π₂ z = 0))) := by
    generalize (0 : M) = x₀ at h0 ⊢; generalize (1 : M) = x₁ at h1 ⊢
    kdefinability
  refine KDef.of_iff (Q := _) this fun v => ?_
  simp only [mem_ext_iff (x := v 0), mem_charReal_iff]
  exact Iff.rfl

lemma charReal_mem (S : M) : charReal S ∈ (ω : M) ^ (ω : M) := by
  refine mem_function.intro (fun z hz => (mem_charReal_iff.1 hz).1) fun n hn => ?_
  by_cases h : n ∈ S
  · refine ⟨1, mem_charReal_iff.2 ⟨kpair_mem_iff.2 ⟨hn, one_mem_ω⟩, by simp [h]⟩, fun y hy => ?_⟩
    simpa [h] using (mem_charReal_iff.1 hy).2
  · refine ⟨0, mem_charReal_iff.2 ⟨kpair_mem_iff.2 ⟨hn, zero_mem_ω⟩, by simp [h]⟩, fun y hy => ?_⟩
    simpa [h] using (mem_charReal_iff.1 hy).2

lemma charReal_value_iff {S n : M} (hn : n ∈ (ω : M)) : (charReal S) ‘ n = 1 ↔ n ∈ S := by
  have h := (mem_charReal_iff.1 (kpair_value_mem (charReal_mem S) hn)).2
  simp only [kpair.π₁_kpair, kpair.π₂_kpair] at h
  constructor
  · intro h1
    rcases h with ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · rw [h1] at h; exact absurd h FFL.FirstOrder.SetTheory.one_ne_zero
  · intro hS
    rcases h with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd hS h

/-! ### Codes of sequences of sets of reals -/

/-- The code of the pair `(i, k)` for the coding `j`. -/
noncomputable def jp (j i k : M) : M := (j ‘ i) ‘ k

instance jp.kdefinable {K : Set M} : KFun₃ K (jp : M → M → M → M) := by unfold jp; kdefinability

instance jp.definable : ℒₛₑₜ-function₃[M] jp := KDef.definable (K := (∅ : Set M)) inferInstance

lemma jp_mem {j i k : M} (hj : IsCoding j) (hi : i ∈ (ω : M)) (hk : k ∈ (ω : M))
    : jp j i k ∈ (ω : M) :=
  value_mem (value_mem hj.1 hi) hk

lemma jp_inj {j n m k l : M} (hj : IsCoding j) (hn : n ∈ (ω : M)) (hm : m ∈ (ω : M))
    (hk : k ∈ (ω : M)) (hl : l ∈ (ω : M))
    (h : jp j n k = jp j m l) : n = m ∧ k = l := hj.2 _ hn _ hm _ hk _ hl h

/-- `w` codes the inclusions between the sets `h(i)` and the digits that are constant on `h(i)`. -/
def CodesSeq (j h w : M) : Prop := w ∈ (ω : M) ^ (ω : M) ∧
  (∀ i ∈ (ω : M), ∀ k ∈ (ω : M), w ‘ (jp j 0 (jp j i k)) = 1 ↔ h ‘ i ⊆ h ‘ k) ∧
  ∀ i ∈ (ω : M), ∀ n ∈ (ω : M), ∀ m ∈ (ω : M),
    w ‘ (jp j 1 (jp j i (jp j n m))) = 1 ↔ ∀ v ∈ h ‘ i, v ‘ n = m

/-- The set of codes of true statements. -/
noncomputable def seqSet (j h : M) : M := {a ∈ (ω : M) ;
  (∃ i ∈ (ω : M), ∃ k ∈ (ω : M), a = jp j 0 (jp j i k) ∧ h ‘ i ⊆ h ‘ k) ∨
  ∃ i ∈ (ω : M), ∃ n ∈ (ω : M), ∃ m ∈ (ω : M), a = jp j 1 (jp j i (jp j n m)) ∧ ∀ v ∈ h ‘ i,
      v ‘ n = m}

lemma mem_seqSet_iff {j h a : M} : a ∈ seqSet j h ↔ a ∈ (ω : M) ∧
    ((∃ i ∈ (ω : M), ∃ k ∈ (ω : M), a = jp j 0 (jp j i k) ∧ h ‘ i ⊆ h ‘ k) ∨
    ∃ i ∈ (ω : M), ∃ n ∈ (ω : M), ∃ m ∈ (ω : M), a = jp j 1 (jp j i (jp j n m)) ∧
      ∀ v ∈ h ‘ i, v ‘ n = m) := by simp [seqSet]

noncomputable def codeReal (j h : M) : M := charReal (seqSet j h)

lemma codeReal_spec {j h : M} (hj : IsCoding j) : CodesSeq j h (codeReal j h) := by
  have h1 : (1 : M) ∈ (ω : M) := one_mem_ω
  have h01 : (0 : M) ≠ 1 := FFL.FirstOrder.SetTheory.zero_ne_one
  have hjm : ∀ i ∈ (ω : M), ∀ k ∈ (ω : M), jp j i k ∈ (ω : M) := fun i hi k hk => jp_mem hj hi hk
  refine ⟨charReal_mem _, fun i hi k hk => ?_, fun i hi n hn m hm => ?_⟩
  · have hik := hjm i hi k hk
    rw [codeReal, charReal_value_iff (hjm 0 zero_mem_ω _ hik), mem_seqSet_iff]
    constructor
    · rintro ⟨-, ⟨i', hi', k', hk', e, h'⟩ | ⟨i', hi', n', hn', m', hm', e, -⟩⟩
      · obtain ⟨-, e⟩ := hj.2 _ zero_mem_ω _ zero_mem_ω _ hik _ (hjm i' hi' k' hk') e
        obtain ⟨rfl, rfl⟩ := hj.2 _ hi _ hi' _ hk _ hk' e
        exact h'
      · exact absurd (hj.2 _ zero_mem_ω _ h1 _ hik _ (hjm i' hi' _ (hjm n' hn' m' hm')) e).1 h01
    · exact fun h' => ⟨hjm 0 zero_mem_ω _ hik, .inl ⟨i, hi, k, hk, rfl, h'⟩⟩
  · have hnm := hjm n hn m hm
    have hin := hjm i hi _ hnm
    rw [codeReal, charReal_value_iff (hjm 1 h1 _ hin), mem_seqSet_iff]
    constructor
    · rintro ⟨-, ⟨i', hi', k', hk', e, -⟩ | ⟨i', hi', n', hn', m', hm', e, h'⟩⟩
      · exact absurd (hj.2 _ h1 _ zero_mem_ω _ hin _ (hjm i' hi' k' hk') e).1.symm h01
      · obtain ⟨-, e₁⟩ := hj.2 _ h1 _ h1 _ hin _ (hjm i' hi' _ (hjm n' hn' m' hm')) e
        obtain ⟨rfl, e₂⟩ := hj.2 _ hi _ hi' _ hnm _ (hjm n' hn' m' hm') e₁
        obtain ⟨rfl, rfl⟩ := hj.2 _ hn _ hn' _ hm _ hm' e₂
        exact h'
    · exact fun h' => ⟨hjm 1 h1 _ hin, .inr ⟨i, hi, n, hn, m, hm, rfl, h'⟩⟩

lemma one_kelem {K : Set M} : KElem K (1 : M) := by rw [one_eq_succ_zero]; exact num_kelem 1

/-- `a` codes a true inclusion. -/
def InclCode (a j h : M) : Prop := ∃ i ∈ (ω : M), ∃ k ∈ (ω : M), a = jp j 0 (jp j i k) ∧
    h ‘ i ⊆ h ‘ k

/-- `a` codes a digit that is constant on `h(i)`. -/
def DigitCode (a j h : M) : Prop := ∃ i ∈ (ω : M), ∃ n ∈ (ω : M), ∃ m ∈ (ω : M),
  a = jp j 1 (jp j i (jp j n m)) ∧ ∀ v ∈ h ‘ i, v ‘ n = m

instance InclCode.kdefinable {K : Set M} : KDef₃ K (InclCode : M → M → M → Prop) :=
    by unfold InclCode; kdefinability

instance DigitCode.kdefinable {K : Set M} : KDef₃ K (DigitCode : M → M → M → Prop) := by
  have := one_kelem (K := K)
  unfold DigitCode; kdefinability

instance seqSet.kdefinable {K : Set M} : KFun₂ K (seqSet : M → M → M) := by
  have : KDef₃ K (fun y j h : M => ∀ a, a ∈ y ↔ a ∈ (ω : M) ∧ (InclCode a j h ∨ DigitCode a j h))
      := by kdefinability
  refine KDef.of_iff (Q := _) this fun v => ?_
  simp only [mem_ext_iff (x := v 0), mem_seqSet_iff, InclCode, DigitCode]
  exact Iff.rfl

instance codeReal.kdefinable {K : Set M} : KFun₂ K (codeReal : M → M → M) :=
    by unfold codeReal; kdefinability

/-! ### The real given by a sequence of indices -/

/-- The relation on `ω` coded by `w`. -/
noncomputable def wRel (j w : M) : M := {z ∈ (ω : M) ×ˢ (ω : M) ;
  w ‘ (jp j 0 (jp j (kpair.π₁ z) (kpair.π₂ z))) = 1}

lemma mem_wRel_iff {j w i k : M} : ⟨i, k⟩ₖ ∈ wRel j w ↔ (i ∈ (ω : M) ∧ k ∈ (ω : M)) ∧
    w ‘ (jp j 0 (jp j i k)) = 1 := by simp [wRel]

/-- All digits decided along the sequence `r`. -/
noncomputable def wGen (j w r : M) : M := {z ∈ (ω : M) ×ˢ (ω : M) ; ∃ k ∈ (ω : M),
  w ‘ (jp j 1 (jp j ((acc (wRel j w) r) ‘ k) (jp j (kpair.π₁ z) (kpair.π₂ z)))) = 1}

instance wRel.definable : ℒₛₑₜ-function₂[M] wRel := by
  have : ℒₛₑₜ-relation₃[M] (fun a j w => ∀ z, z ∈ a ↔ z ∈ (ω : M) ×ˢ (ω : M) ∧
    w ‘ (jp j 0 (jp j (kpair.π₁ z) (kpair.π₂ z))) = 1) := by definability
  refine this.of_iff fun v => ?_
  simp only [mem_ext_iff (x := v 0), wRel, mem_sep_iff]
  exact Iff.rfl

lemma mem_wGen_iff {j w r z : M} : z ∈ wGen j w r ↔ z ∈ (ω : M) ×ˢ (ω : M) ∧ ∃ k ∈ (ω : M),
    w ‘ (jp j 1 (jp j ((acc (wRel j w) r) ‘ k) (jp j (kpair.π₁ z) (kpair.π₂ z)))) = 1 := by
  simp [wGen]

instance wGen.definable : ℒₛₑₜ-function₃[M] wGen := by
  have : ℒₛₑₜ-relation₄[M] (fun a j w r => ∀ z, z ∈ a ↔ z ∈ (ω : M) ×ˢ (ω : M) ∧ ∃ k ∈ (ω : M),
    w ‘ (jp j 1 (jp j ((acc (wRel j w) r) ‘ k) (jp j (kpair.π₁ z) (kpair.π₂ z)))) = 1) :=
        by definability
  refine this.of_iff fun v => ?_
  simp only [mem_ext_iff (x := v 0), mem_wGen_iff]
  exact Iff.rfl

/-- `y` codes a set of pairs `⟨n, d⟩`. -/
def InDense (j c y n d : M) : Prop := (nth j y 0) ‘ (jp j n (c ‘ d)) = 1

/-- `y` codes a set of finite sequences `d`. -/
def InTrue (j c y d : M) : Prop := (nth j y 1) ‘ (c ‘ d) = 1

/-- The sets coded by `y` are dense. -/
def DenseCode (j c y : M) : Prop :=
  ∀ n ∈ (ω : M), ∀ q ∈ finSeq (ω : M), ∃ d ∈ finSeq (ω : M), q ⊆ d ∧ InDense j c y n d

/-- `r` meets all dense sets coded by `y`. -/
def MeetsAll (j c y r : M) : Prop :=
  ∀ n ∈ (ω : M), ∃ d ∈ finSeq (ω : M), d ⊆ r ∧ InDense j c y n d

/-- Some finite initial segment of `r` is in the second set coded by `y`. -/
def TrueAt (j c y r : M) : Prop := ∃ d ∈ finSeq (ω : M), d ⊆ r ∧ InTrue j c y d

/-- The dense sets coded by `y` decide whether `wGen j w r` belongs to `A`. -/
def DecisionCode (j c A w y : M) : Prop := y ∈ (ω : M) ^ (ω : M) ∧ DenseCode j c y ∧
    ¬ InTrue j c y ∅ ∧
  ∀ r ∈ (ω : M) ^ (ω : M), MeetsAll j c y r → (wGen j w r ∈ A ↔ TrueAt j c y r)

end ADPlus
