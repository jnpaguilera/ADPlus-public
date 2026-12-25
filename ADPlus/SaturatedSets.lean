import ADPlus.DefinableChoice

/-!
# Saturated sets of finite sequences

Let `U` be a nonprincipal ultrafilter on the subsets of `ω` in `OD p`, with `U ∈ OD p` (`IsUF p
U`). A set `V` of finite sequences is *saturated* (`Sat U V`) if `s ∈ V` iff `{i : s⌢i ∈ V} ∈ U`.
A real `g` is *generic* (`Gen p U g`) if for every relation `N ∈ OD p` between finite sequences
`s` and numbers `i` such that `{i : N(s, i)} ∈ U` for all `s`, the relation `N(g ↾ k, g(k))` holds
for all large `k`.

`sat_union`: let `f` be a family in `OD p` of saturated sets, indexed by `E`. There is a saturated
set `V ∈ OD p` that contains all members of the family, such that every generic real whose initial
segments are eventually in `V` has its initial segments eventually in one member of the family.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- `U` is a nonprincipal ultrafilter on the subsets of `ω` in `OD p`, and `U ∈ OD p`. -/
structure IsUF (p U : M) : Prop where
  mem : U ∈ OD p
  sub : ∀ a ∈ U, a ⊆ (ω : M)
  mem_OD : ∀ a ∈ U, a ∈ OD p
  or : ∀ a ∈ OD p, a ⊆ (ω : M) → a ∈ U ∨ (ω : M) \ a ∈ U
  inter : ∀ a ∈ U, ∀ b ∈ U, a ∩ b ∈ U
  up : ∀ a ∈ U, ∀ b ∈ OD p, b ⊆ (ω : M) → a ⊆ b → b ∈ U
  unbounded : ∀ a ∈ U, ∀ m ∈ (ω : M), ∃ i ∈ a, i ∉ m

/-- The set of all `i` with `s⌢i ∈ V`. -/
noncomputable def nxt (V s : M) : M := {i ∈ (ω : M) ; append s i ∈ V}

lemma mem_nxt_iff {V s i : M} : i ∈ nxt V s ↔ i ∈ (ω : M) ∧ append s i ∈ V := by simp [nxt]

instance append.kdefinable {K : Set M} : KFun₂ K (append : M → M → M) := by
  unfold append; kdefinability

instance nxt.kdefinable {K : Set M} : KFun₂ K (nxt : M → M → M) := by
  have : KDef₃ K (fun a V s : M => ∀ i, i ∈ a ↔ i ∈ (ω : M) ∧ append s i ∈ V) := by kdefinability
  refine KDef.of_iff (Q := _) this fun v => ?_
  simp only [mem_ext_iff (x := v 0), mem_nxt_iff]
  exact Iff.rfl

/-- `V` is saturated. -/
def Sat (U V : M) : Prop := ∀ s ∈ finSeq (ω : M), s ∈ V ↔ nxt V s ∈ U

instance Sat.kdefinable {K : Set M} : KDef₂ K (Sat : M → M → Prop) := by unfold Sat; kdefinability

/-- `g` is generic for `U`. -/
def Gen (p U g : M) : Prop := g ∈ (ω : M) ^ (ω : M) ∧ ∀ N ∈ OD p,
  (∀ s ∈ finSeq (ω : M), ∃ a ∈ U, ∀ i ∈ a, ⟨s, i⟩ₖ ∈ N) →
    ∃ n ∈ (ω : M), ∀ k ∈ (ω : M), n ⊆ k → ⟨g ↾ k, g ‘ k⟩ₖ ∈ N

instance Gen.kdefinable {K : Set M} : KDef₃ K (Gen : M → M → M → Prop) := by
  unfold Gen; kdefinability

/-- The initial segments of `g` are eventually in `V`. -/
def Ev (g V : M) : Prop := ∃ n ∈ (ω : M), ∀ k ∈ (ω : M), n ⊆ k → g ↾ k ∈ V

instance Ev.kdefinable {K : Set M} : KDef₂ K (Ev : M → M → Prop) := by unfold Ev; kdefinability

namespace IsUF

variable {p U : M} (h : IsUF p U)

include h

lemma not_empty : ∅ ∉ U := fun h' => by
  obtain ⟨i, hi, -⟩ := h.unbounded _ h' 0 zero_mem_ω; exact not_mem_empty hi

lemma not_both {a : M} (h₁ : a ∈ U) (h₂ : (ω : M) \ a ∈ U) : False := by
  have := h.inter _ h₁ _ h₂
  rw [show a ∩ ((ω : M) \ a) = ∅ by
    ext i; simp only [mem_inter_iff, mem_sdiff_iff]
    exact iff_of_false (fun h => h.2.2 h.1) not_mem_empty] at this
  exact h.not_empty this

lemma compl_iff {a : M} (ha : a ∈ OD p) (haω : a ⊆ (ω : M)) : (ω : M) \ a ∈ U ↔ a ∉ U :=
  ⟨fun h₁ h₂ => h.not_both h₂ h₁, fun h₁ => (h.or a ha haω).resolve_left h₁⟩

lemma omega : (ω : M) ∈ U := by
  refine (h.or _ (OD.omega p) (subset_refl _)).resolve_right fun h' => ?_
  rw [show (ω : M) \ ω = ∅ by
    ext i; simp only [mem_sdiff_iff]
    exact iff_of_false (fun h => h.2 h.1) not_mem_empty] at h'
  exact h.not_empty h'

omit h in
lemma nxt_mem_OD {V s : M} (hV : V ∈ OD p) (hs : s ∈ finSeq (ω : M)) : nxt V s ∈ OD p :=
  OD.fun₂ nxt inferInstance hV (OD.seq hs)

end IsUF

/-- **Use of genericity.** A definable relation `Q(s, i)` that holds for almost all `i`, for every
`s`, holds along a generic real from some place on. -/
lemma Gen.eventually {p U g : M} (hg : Gen p U g) (Q : M → M → Prop) (hQ : KDef₂ (OD p) Q)
    (h : ∀ s ∈ finSeq (ω : M), ∃ a ∈ U, ∀ i ∈ a, i ∈ (ω : M) → Q s i) (hU : ∀ a ∈ U, a ⊆ (ω : M)) :
    ∃ n ∈ (ω : M), ∀ k ∈ (ω : M), n ⊆ k → Q (g ↾ k) (g ‘ k) := by
  obtain ⟨N, hN, hNQ⟩ := (OD.isDefClosed p).sep_mem (A := finSeq (ω : M) ×ˢ (ω : M))
    (P := fun z => Q (kpair.π₁ z) (kpair.π₂ z)) (by clear * - hQ; kdefinability)
    ((OD.isDefClosed p).prod_mem (OD.seqs p) (OD.omega p))
  obtain ⟨n, hn, h'⟩ := hg.2 N hN fun s hs => by
    obtain ⟨a, ha, haQ⟩ := h s hs
    exact ⟨a, ha, fun i hi => (hNQ _).2 ⟨kpair_mem_iff.2 ⟨hs, hU a ha i hi⟩, by
      simpa using haQ i hi (hU a ha i hi)⟩⟩
  exact ⟨n, hn, fun k hk hnk => by simpa using ((hNQ _).1 (h' k hk hnk)).2⟩

lemma restrict_succ_append {g k : M} (hg : g ∈ (ω : M) ^ (ω : M)) (hk : k ∈ (ω : M)) :
    g ↾ (succ k) = append (g ↾ k) (g ‘ k) := by
  rw [restrict_succ_eq hg hk, append, domain_restrict_of_play hg hk]

/-- Induction on `k ⊇ n`. -/
lemma nat_le_induction {n : M} (hn : n ∈ (ω : M)) (P : M → Prop) (hP : ℒₛₑₜ-predicate P) (h₀ : P n)
    (h₁ : ∀ k ∈ (ω : M), n ⊆ k → P k → P (succ k)) : ∀ k ∈ (ω : M), n ⊆ k → P k := by
  apply naturalNumber_induction
  · clear * - hP; definability
  · intro h
    rw [show (0 : M) = n from subset_antisymm (by simp [zero_def]) h]; exact h₀
  · intro k hk ih h
    have := IsOrdinal.nat hn
    have := IsOrdinal.nat (ω_succ_closed hk)
    rcases IsOrdinal.subset_iff.1 h with rfl | h
    · exact h₀
    · have hnk : n ⊆ k := sub_of_not_mem hn hk fun hkn => by
        rcases mem_succ_iff.1 h with rfl | h
        · exact mem_irrefl _ hkn
        · exact mem_irrefl _ ((IsOrdinal.nat hn).transitive _ hkn _ h)
      exact h₁ k hk hnk (ih hnk)

/-- **Dichotomy**: the initial segments of a generic real are eventually in a saturated set or
eventually outside it. -/
lemma Sat.dichotomy {p U V g : M} (hU : IsUF p U) (hV : V ∈ OD p) (hs : Sat U V) (hg : Gen p U g) :
    Ev g V ∨ ∃ n ∈ (ω : M), ∀ k ∈ (ω : M), n ⊆ k → g ↾ k ∉ V := by
  have hVk : KElem (OD p) V := .of_mem hV
  obtain ⟨n, hn, h⟩ := hg.eventually (fun s i => s ∈ V ↔ append s i ∈ V)
    (by clear * - hVk; kdefinability) (fun s hsf => by
      by_cases hsV : s ∈ V
      · exact ⟨_, (hs s hsf).1 hsV, fun i hi _ => iff_of_true hsV (mem_nxt_iff.1 hi).2⟩
      · refine ⟨(ω : M) \ nxt V s, (hU.compl_iff (IsUF.nxt_mem_OD hV hsf) fun i hi =>
          (mem_nxt_iff.1 hi).1).2 fun h => hsV ((hs s hsf).2 h), fun i hi hiω =>
          iff_of_false hsV fun h => (mem_sdiff_iff.1 hi).2 (mem_nxt_iff.2 ⟨hiω, h⟩)⟩) hU.sub
  have key : ∀ k ∈ (ω : M), n ⊆ k → (g ↾ k ∈ V ↔ g ↾ n ∈ V) :=
    nat_le_induction hn _ (by clear * -; definability) Iff.rfl fun k hk hnk ih => by
      rw [restrict_succ_append hg.1 hk, ← h k hk hnk, ih]
  by_cases h' : g ↾ n ∈ V
  · exact .inl ⟨n, hn, fun k hk hnk => (key k hk hnk).2 h'⟩
  · exact .inr ⟨n, hn, fun k hk hnk h'' => h' ((key k hk hnk).1 h'')⟩

lemma Ev.not_both {g V n : M} (h : Ev g V) (hn : n ∈ (ω : M))
    (h' : ∀ k ∈ (ω : M), n ⊆ k → g ↾ k ∉ V) : False := by
  obtain ⟨m, hm, h⟩ := h
  obtain ⟨k, hk, h₁, h₂⟩ := exists_nat_max hm hn
  exact h' k hk h₂ (h k hk h₁)

lemma Sat.compl {p U V : M} (hU : IsUF p U) (hV : V ∈ OD p) (hs : Sat U V) :
    Sat U (finSeq (ω : M) \ V) := fun s hsf => by
  have e : nxt (finSeq (ω : M) \ V) s = (ω : M) \ nxt V s := by
    ext i
    simp only [mem_nxt_iff, mem_sdiff_iff]
    constructor
    · rintro ⟨h₁, -, h₂⟩; exact ⟨h₁, fun h => h₂ h.2⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨h₁, (append_fs hsf h₁).1, fun h => h₂ ⟨h₁, h⟩⟩
  rw [e, hU.compl_iff (IsUF.nxt_mem_OD hV hsf) fun i hi => (mem_nxt_iff.1 hi).1, mem_sdiff_iff,
    hs s hsf]
  exact ⟨fun h => h.2, fun h => ⟨hsf, h⟩⟩

/-! ### The saturation of a union -/

/-- The next stage of the saturation of `π₁ z` for the ultrafilter `π₂ z`. -/
noncomputable def satStep (z f : M) : M := {s ∈ finSeq (ω : M) ; s ∈ kpair.π₁ z ∨
  ∃ a ∈ kpair.π₂ z, ∀ i ∈ a, ∃ β ∈ domain f, append s i ∈ f ‘ β}

lemma mem_satStep_iff {z f s : M} : s ∈ satStep z f ↔ s ∈ finSeq (ω : M) ∧ (s ∈ kpair.π₁ z ∨
    ∃ a ∈ kpair.π₂ z, ∀ i ∈ a, ∃ β ∈ domain f, append s i ∈ f ‘ β) := by simp [satStep]

instance satStep.kdefinable {K : Set M} : KFun₂ K (satStep : M → M → M) := by
  have : KDef₃ K (fun a z f : M => ∀ s, s ∈ a ↔ s ∈ finSeq (ω : M) ∧ (s ∈ kpair.π₁ z ∨
    ∃ a ∈ kpair.π₂ z, ∀ i ∈ a, ∃ β ∈ domain f, append s i ∈ f ‘ β)) := by kdefinability
  refine KDef.of_iff (Q := _) this fun v => ?_
  simp only [mem_ext_iff (x := v 0), mem_satStep_iff]
  exact Iff.rfl

/-- The stage `α` of the saturation of `V₀`. -/
noncomputable def satStage (V₀ U α : M) : M := trec satStep ⟨V₀, U⟩ₖ α

instance satStage.kdefinable {K : Set M} : KFun₃ K (satStage : M → M → M → M) := by
  have := trec_kdefinable (satStep.kdefinable (K := K))
  unfold satStage; kdefinability

instance satStage.definable : ℒₛₑₜ-function₃[M] satStage := KDef.definable (K := (∅ : Set M))
    inferInstance

lemma mem_satStage_iff {V₀ U α s : M} (hα : IsOrdinal α) : s ∈ satStage V₀ U α ↔
    s ∈ finSeq (ω : M) ∧ (s ∈ V₀ ∨ ∃ a ∈ U, ∀ i ∈ a, ∃ β ∈ α, append s i ∈ satStage V₀ U β) := by
  obtain ⟨f, -, hd, hv, h⟩ := trec_spec (F := satStep) (p := ⟨V₀, U⟩ₖ)
    (KFun₂.definable₁ (satStep.kdefinable (K := (∅ : Set M))) _) hα
  rw [satStage, h, mem_satStep_iff, kpair.π₁_kpair, kpair.π₂_kpair, hd]
  refine and_congr_right fun _ => or_congr_right (exists_congr fun a => and_congr_right fun _ =>
    forall₂_congr fun i _ => exists_congr fun β => and_congr_right fun hβ => ?_)
  rw [hv β hβ]; exact Iff.rfl

/-- The union of the stages. -/
lemma exists_saturation {p U V₀ : M} (hU : IsUF p U) (hV₀ : V₀ ∈ OD p) (hsub : V₀ ⊆ finSeq (ω : M))
    (hV₀s : ∀ s ∈ V₀, nxt V₀ s ∈ U) : ∃ V ∈ OD p, V ⊆ finSeq (ω : M) ∧ V₀ ⊆ V ∧ Sat U V ∧
      ∀ s, s ∈ V ↔ ∃ α, IsOrdinal α ∧ s ∈ satStage V₀ U α := by
  obtain ⟨V, hV, hVm⟩ := (OD.isDefClosed p).sep_mem (A := finSeq (ω : M))
    (P := fun s => ∃ α, IsOrdinal α ∧ s ∈ satStage V₀ U α) (by
      have h₁ : KElem (OD p) V₀ := .of_mem hV₀
      have h₂ : KElem (OD p) U := .of_mem hU.mem
      clear * - h₁ h₂; kdefinability) (OD.seqs p)
  have hVi : ∀ s, s ∈ V ↔ ∃ α, IsOrdinal α ∧ s ∈ satStage V₀ U α := fun s =>
    (hVm s).trans ⟨fun h => h.2, fun ⟨α, hα, h⟩ => ⟨((mem_satStage_iff hα).1 h).1, α, hα, h⟩⟩
  have hVs : V ⊆ finSeq (ω : M) := fun s hs => ((hVm s).1 hs).1
  have h₀ : V₀ ⊆ V := fun s hs => (hVi s).2
    ⟨∅, .empty, (mem_satStage_iff .empty).2 ⟨hsub s hs, .inl hs⟩⟩
  refine ⟨V, hV, hVs, h₀, fun s hs => ⟨fun h => ?_, fun h => ?_⟩, hVi⟩
  · obtain ⟨α, hα, h⟩ := (hVi s).1 h
    have hn := IsUF.nxt_mem_OD hV hs
    have hnω : nxt V s ⊆ (ω : M) := fun i hi => (mem_nxt_iff.1 hi).1
    rcases ((mem_satStage_iff hα).1 h).2 with h | ⟨a, ha, h⟩
    · exact hU.up _ (hV₀s s h) _ hn hnω fun i hi =>
        mem_nxt_iff.2 ⟨(mem_nxt_iff.1 hi).1, h₀ _ (mem_nxt_iff.1 hi).2⟩
    · refine hU.up a ha _ hn hnω fun i hi => mem_nxt_iff.2 ⟨hU.sub a ha i hi, ?_⟩
      obtain ⟨β, hβ, h⟩ := h i hi
      exact (hVi _).2 ⟨β, .of_mem hβ, h⟩
  · obtain ⟨γ, hγ, hb⟩ : ∃ γ, IsOrdinal γ ∧ ∀ i ∈ nxt V s, ∃ β ∈ γ, append s i ∈ satStage V₀ U β :=
      exists_ordinal_bound (nxt V s) (fun i γ => ∃ β ∈ γ, append s i ∈ satStage V₀ U β)
        (by clear * -; definability) (fun _ _ _ _ _ hαβ ⟨δ, hδ, h'⟩ => ⟨δ, hαβ _ hδ, h'⟩)
        fun i hi => by
          obtain ⟨α, hα, h'⟩ := (hVi _).1 (mem_nxt_iff.1 hi).2
          exact ⟨succ α, hα.succ, α, mem_succ_self α, h'⟩
    exact (hVi s).2 ⟨γ, hγ, (mem_satStage_iff hγ).2 ⟨hs, .inr ⟨_, h, hb⟩⟩⟩

/-- A generic real whose initial segments are eventually in the saturation of `V₀` has arbitrarily
long initial segments in `V₀`. -/
lemma exists_mem_of_ev {p U V V₀ g m : M} (hU : IsUF p U) (hV₀ : V₀ ∈ OD p)
    (hV : ∀ s, s ∈ V ↔ ∃ α, IsOrdinal α ∧ s ∈ satStage V₀ U α) (hg : Gen p U g) (h : Ev g V)
    (hm : m ∈ (ω : M)) : ∃ k ∈ (ω : M), m ⊆ k ∧ g ↾ k ∈ V₀ := by
  obtain ⟨n₁, hn₁, h₁⟩ := h
  obtain ⟨n₂, hn₂, h₂⟩ := hg.eventually (fun s i => ∀ α, IsOrdinal α → s ∈ satStage V₀ U α →
    s ∉ V₀ → ∃ β ∈ α, append s i ∈ satStage V₀ U β) (by
      have h₁ : KElem (OD p) V₀ := .of_mem hV₀
      have h₂ : KElem (OD p) U := .of_mem hU.mem
      clear * - h₁ h₂; kdefinability) (fun s hs => by
      by_cases hex : ∃ α, IsOrdinal α ∧ s ∈ satStage V₀ U α
      · -- use the least stage that contains `s`
        obtain ⟨α, ⟨hα, hsα, hmin⟩, -⟩ := exists_least_ordinal (fun α => s ∈ satStage V₀ U α)
          (by clear * -; definability) hex
        rcases ((mem_satStage_iff hα).1 hsα).2 with h | ⟨a, ha, h⟩
        · exact ⟨_, hU.omega, fun i _ _ α _ _ h' => absurd h h'⟩
        · refine ⟨a, ha, fun i hi _ α' hα' hs' _ => ?_⟩
          obtain ⟨β, hβ, h'⟩ := h i hi
          refine ⟨β, ?_, h'⟩
          rcases IsOrdinal.mem_trichotomy (α := α') (β := α) with h | rfl | h
          · exact absurd hs' (hmin _ h)
          · exact hβ
          · exact hα'.transitive _ h _ hβ
      · exact ⟨_, hU.omega, fun i _ _ α hα hs' _ => absurd ⟨α, hα, hs'⟩ hex⟩) hU.sub
  obtain ⟨l, hl, hl₁, hl₂⟩ := exists_nat_max hn₁ hn₂
  obtain ⟨n, hn, hnl, hnm⟩ := exists_nat_max hl hm
  by_contra! hcon
  obtain ⟨α₀, hα₀, hs₀⟩ := (hV _).1 (h₁ n hn (subset_trans hl₁ hnl))
  obtain ⟨α, ⟨hα, ⟨k, hk, hnk, hkα⟩, hmin⟩, -⟩ := exists_least_ordinal
    (fun α => ∃ k ∈ (ω : M), n ⊆ k ∧ g ↾ k ∈ satStage V₀ U α) (by clear * -; definability)
    ⟨α₀, hα₀, n, hn, subset_refl _, hs₀⟩
  obtain ⟨β, hβ, h'⟩ := h₂ k hk (subset_trans hl₂ (subset_trans hnl hnk)) α hα hkα
    (hcon k hk (subset_trans hnm hnk))
  rw [← restrict_succ_append hg.1 hk] at h'
  exact hmin β hβ ⟨succ k, ω_succ_closed hk, subset_trans hnk fun z hz => mem_succ_iff.2 (.inr hz),
    h'⟩

/-- A generic real whose initial segments are cofinally in the union of a family of saturated sets
has its initial segments eventually in one of them. -/
lemma exists_part {p q U V₀ E f g : M} (hU : IsUF p U) (hq : q ∈ OD p) (hE : E ∈ OD p)
    (hEq : ∀ C ∈ E, C ∈ OD q)
    (hf : f ∈ OD p) (hfs : ∀ C ∈ E, Sat U (f ‘ C)) (hV₀ : ∀ s, s ∈ V₀ ↔ s ∈ finSeq (ω : M) ∧
      ∃ C ∈ E, s ∈ f ‘ C) (hg : Gen p U g)
    (hcof : ∀ m ∈ (ω : M), ∃ k ∈ (ω : M), m ⊆ k ∧ g ↾ k ∈ V₀) : ∃ C ∈ E, Ev g (f ‘ C) := by
  obtain ⟨n, hn, h₂⟩ := hg.eventually (fun s i => ∀ C ∈ E, s ∈ f ‘ C →
    (∀ D ∈ E, s ∈ f ‘ D → odIdx q D ∉ odIdx q C) → append s i ∈ f ‘ C) (by
      have h₁ : KElem (OD p) q := .of_mem hq
      have h₂ : KElem (OD p) E := .of_mem hE
      have h₃ : KElem (OD p) f := .of_mem hf
      clear * - h₁ h₂ h₃; kdefinability) (fun s hs => by
      by_cases hex : ∃ C ∈ E, s ∈ f ‘ C ∧ ∀ D ∈ E, s ∈ f ‘ D → odIdx q D ∉ odIdx q C
      · obtain ⟨C, hC, hsC, hmin⟩ := hex
        refine ⟨_, (hfs C hC s hs).1 hsC, fun i hi _ D hD hsD hminD => ?_⟩
        have h₁ := hmin D hD hsD
        have h₂ := hminD C hC hsC
        have := odIdx_ordinal q C; have := odIdx_ordinal q D
        have : C = D := odIdx_inj (hEq C hC) (hEq D hD) (by
          rcases IsOrdinal.mem_trichotomy (α := odIdx q C) (β := odIdx q D) with h | h | h
          exacts [absurd h h₂, h, absurd h h₁])
        exact this ▸ (mem_nxt_iff.1 hi).2
      · exact ⟨_, hU.omega, fun i _ _ C hC hsC hmin => absurd ⟨C, hC, hsC, hmin⟩ hex⟩) hU.sub
  obtain ⟨k₀, hk₀, hnk₀, hk₀V⟩ := hcof n hn
  obtain ⟨-, C₀, hC₀, hkC₀⟩ := (hV₀ _).1 hk₀V
  obtain ⟨ξ, ⟨-, ⟨k, hk, hnk, C, hC, hkC, rfl⟩, hmin⟩, -⟩ := exists_least_ordinal
    (fun ξ => ∃ k ∈ (ω : M), n ⊆ k ∧ ∃ C ∈ E, g ↾ k ∈ f ‘ C ∧ ξ = odIdx q C)
    (by clear * -; definability) ⟨_, odIdx_ordinal q C₀, k₀, hk₀, hnk₀, C₀, hC₀, hkC₀, rfl⟩
  refine ⟨C, hC, k, hk, nat_le_induction hk _ (by clear * -; definability) hkC
    fun l hl hkl ih => ?_⟩
  rw [restrict_succ_append hg.1 hl]
  have hnl := subset_trans hnk hkl
  exact h₂ l hl hnl C hC ih fun D hD hlD hlt => hmin _ hlt ⟨l, hl, hnl, D, hD, hlD, rfl⟩

end ADPlus
