import ADPlus.InnerModel
import ADPlus.Plays

/-!
# Rank functions of wellfounded relations

In an arbitrary model `M` of ZF, every wellfounded relation `E` on a set `X` has a rank function
(`exists_rank`), and it is unique (`IsRankFunction.eq`). Wellfoundedness is meant in the sense of
`M`: every nonempty subset of `X` that belongs to `M` has a minimal element.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The elements of `X` all of whose predecessors belong to some value of `f`. -/
noncomputable def rkStep (X E f : M) : M :=
  {x ∈ X ; ∀ y ∈ X, ⟨y, x⟩ₖ ∈ E → ∃ β w, ⟨β, w⟩ₖ ∈ f ∧ y ∈ w}

lemma mem_rkStep_iff {X E f x : M} : x ∈ rkStep X E f ↔
    x ∈ X ∧ ∀ y ∈ X, ⟨y, x⟩ₖ ∈ E → ∃ β w, ⟨β, w⟩ₖ ∈ f ∧ y ∈ w := by
  simp only [rkStep, mem_sep_iff]

lemma rkStep_definable (X E : M) : ℒₛₑₜ-function₁ (rkStep X E) := by
  have : ℒₛₑₜ-relation (fun a f : M => ∀ x, x ∈ a ↔
    x ∈ X ∧ ∀ y ∈ X, ⟨y, x⟩ₖ ∈ E → ∃ β w, ⟨β, w⟩ₖ ∈ f ∧ y ∈ w) := by definability
  refine this.of_iff fun v => ?_
  simp only [mem_ext_iff (x := v 0), mem_rkStep_iff]
  exact Iff.rfl

/-- Every nonempty subset of `X` has an `E`-minimal element. -/
def WellFoundedOn (X E : M) : Prop :=
  ∀ S : M, S ⊆ X → (∃ x, x ∈ S) → ∃ z ∈ S, ∀ y ∈ S, ⟨y, z⟩ₖ ∉ E

/-- `ρ` is the rank function of the relation `E` on `X`: `ρ(x)` is the least ordinal greater than
all `ρ(y)` for `y ∈ X` with `⟨y, x⟩ ∈ E`. -/
def IsRankFunction (X E ρ : M) : Prop :=
  IsFunction ρ ∧ domain ρ = X ∧ ∀ x ∈ X, IsOrdinal (ρ ‘ x) ∧
    ∀ ξ, ξ ∈ ρ ‘ x ↔ ∃ y ∈ X, ⟨y, x⟩ₖ ∈ E ∧ ξ ∈ succ (ρ ‘ y)

/-- Every wellfounded relation has a rank function. -/
theorem exists_rank {X E : M} (hwf : WellFoundedOn X E) : ∃ ρ : M, IsRankFunction X E ρ := by
  let W : M → M := Replacement.transfiniteRec (rkStep X E) (rkStep_definable X E)
  have hWd : ℒₛₑₜ-function₁ W := Replacement.transfiniteRec_definable _
  have hW : ∀ α : M, IsOrdinal α → ∀ x, x ∈ W α ↔
      x ∈ X ∧ ∀ y ∈ X, ⟨y, x⟩ₖ ∈ E → ∃ β ∈ α, y ∈ W β := by
    intro α hα x
    rw [show W α = _ from Replacement.transfiniteRec_spec _ _ (IsOrdinal.toOrdinal α),
      mem_rkStep_iff]
    refine and_congr_right fun _ => forall₃_congr fun y _ _ => ?_
    simp only [repl_spec, kpair_iff]
    constructor
    · rintro ⟨β, w, ⟨β', hβ', rfl, rfl⟩, h⟩; exact ⟨_, hβ', h⟩
    · rintro ⟨β, hβ, h⟩; exact ⟨β, _, ⟨β, hβ, rfl, rfl⟩, h⟩
  let Q : M → M → Prop := fun x α => IsOrdinal α ∧ x ∈ W α ∧ ∀ β ∈ α, ¬ x ∈ W β
  have hQd : ℒₛₑₜ-relation Q := by unfold Q; clear * - hWd; definability
  have hlow : ∀ x, (∃ α, IsOrdinal α ∧ x ∈ W α) → ∃! α, Q x α := fun x h =>
    exists_least_ordinal (fun α => x ∈ W α) (by clear * - hWd; definability) h
  -- every element of `X` has a rank
  have hall : ∀ x ∈ X, ∃! α, Q x α := by
    obtain ⟨S, hS⟩ := separation_exists X (fun x => ¬ ∃ α, IsOrdinal α ∧ x ∈ W α)
      (by clear * - hWd; definability)
    have hemp : ∀ x, x ∉ S := by
      by_contra! hne
      obtain ⟨z, hz, hmin⟩ := hwf S (fun x hx => ((hS x).1 hx).1) hne
      obtain ⟨hzX, hzW⟩ := (hS z).1 hz
      obtain ⟨P, hP⟩ := separation_exists X (fun y => ⟨y, z⟩ₖ ∈ E) (by clear * -; definability)
      have hPQ : ∀ y ∈ P, ∃! α, Q y α := fun y hy => hlow y (by
        by_contra hcon
        exact hmin y ((hS y).2 ⟨((hP y).1 hy).1, hcon⟩) ((hP y).1 hy).2)
      obtain ⟨Z, hZ⟩ := replacement_rel_exists_of_mem_existsUnique P Q hPQ hQd
      have hσ : IsOrdinal (⋃ˢ Z) := IsOrdinal.sUnion fun α hα => by
        obtain ⟨y, -, h⟩ := (hZ α).1 hα; exact h.1
      refine hzW ⟨succ (⋃ˢ Z), hσ.succ, (hW _ hσ.succ z).2 ⟨hzX, fun y hy hyz => ?_⟩⟩
      obtain ⟨α, hα, -⟩ := hPQ y ((hP y).2 ⟨hy, hyz⟩)
      have hαZ : α ∈ Z := (hZ α).2 ⟨y, (hP y).2 ⟨hy, hyz⟩, hα⟩
      have := hα.1
      refine ⟨α, mem_succ_iff.2 ?_, hα.2.1⟩
      exact IsOrdinal.subset_iff.1 (subset_sUnion_of_mem hαZ)
    exact fun x hx => hlow x (by by_contra hcon; exact hemp x ((hS x).2 ⟨hx, hcon⟩))
  -- the rank function
  obtain ⟨Y, hY⟩ := replacement_rel_exists_of_mem_existsUnique X Q hall hQd
  obtain ⟨ρ, hρ⟩ := separation_exists (X ×ˢ Y) (fun p => ∃ x α, p = ⟨x, α⟩ₖ ∧ Q x α)
    (by clear * - hQd; definability)
  have hρ' : ∀ x α, ⟨x, α⟩ₖ ∈ ρ ↔ x ∈ X ∧ Q x α := fun x α => by
    rw [hρ, kpair_mem_iff]
    constructor
    · rintro ⟨⟨hx, -⟩, x', α', h, hq⟩
      obtain ⟨rfl, rfl⟩ := kpair_iff.1 h
      exact ⟨hx, hq⟩
    · rintro ⟨hx, hq⟩
      exact ⟨⟨hx, (hY α).2 ⟨x, hx, hq⟩⟩, x, α, rfl, hq⟩
  have hρf : ρ ∈ Y ^ X := mem_function.intro (fun p hp => ((hρ p).1 hp).1) fun x hx => by
    obtain ⟨α, hα, hu⟩ := hall x hx
    exact ⟨α, (hρ' x α).2 ⟨hx, hα⟩, fun α' h => hu α' ((hρ' x α').1 h).2⟩
  have hval : ∀ x ∈ X, Q x (ρ ‘ x) := fun x hx => ((hρ' _ _).1 (kpair_value_mem hρf hx)).2
  refine ⟨ρ, IsFunction.of_mem hρf, domain_eq_of_mem_function hρf, fun x hx =>
    ⟨(hval x hx).1, fun ξ => ⟨fun hξ => ?_, ?_⟩⟩⟩
  · obtain ⟨ho, hxW, hmin⟩ := hval x hx
    have hξo : IsOrdinal ξ := IsOrdinal.of_mem hξ
    have h := hmin ξ hξ
    rw [hW ξ hξo] at h
    push Not at h
    obtain ⟨y, hy, hyx, hyW⟩ := h hx
    refine ⟨y, hy, hyx, ?_⟩
    obtain ⟨ho', hy', -⟩ := hval y hy
    rcases IsOrdinal.mem_trichotomy (α := ξ) (β := ρ ‘ y) with h | h | h
    · exact mem_succ_iff.2 (.inr h)
    · exact mem_succ_iff.2 (.inl h)
    · exact absurd hy' (hyW _ h)
  · rintro ⟨y, hy, hyx, hξ⟩
    obtain ⟨ho, hxW, -⟩ := hval x hx
    obtain ⟨ho', -, hmin⟩ := hval y hy
    obtain ⟨β, hβ, hyβ⟩ := ((hW _ ho x).1 hxW).2 y hy hyx
    have hβo : IsOrdinal β := IsOrdinal.of_mem hβ
    have hle : ρ ‘ y ∈ ρ ‘ x := by
      rcases IsOrdinal.mem_trichotomy (α := ρ ‘ y) (β := β) with h | h | h
      · exact ho.transitive _ hβ _ h
      · exact h ▸ hβ
      · exact absurd hyβ (hmin _ h)
    rcases mem_succ_iff.1 hξ with rfl | hξ
    · exact hle
    · exact ho.transitive _ hle _ hξ


/-- The rank function is unique, also when it is given on a set `X'` containing `X` such that every
`E'`-predecessor of an element of `X` belongs to `X`. -/
theorem IsRankFunction.eq {X X' E E' ρ ρ' : M} (hwf : WellFoundedOn X E) (h : IsRankFunction X E ρ)
    (h' : IsRankFunction X' E' ρ') (hX : X ⊆ X')
    (hE : ∀ x ∈ X, ∀ y, (y ∈ X' ∧ ⟨y, x⟩ₖ ∈ E') ↔ (y ∈ X ∧ ⟨y, x⟩ₖ ∈ E)) :
    ∀ x ∈ X, ρ ‘ x = ρ' ‘ x := by
  obtain ⟨S, hS⟩ := separation_exists X (fun x => ρ ‘ x ≠ ρ' ‘ x) (by clear * -; definability)
  by_contra! hne
  obtain ⟨x₀, hx₀, hx₀'⟩ := hne
  obtain ⟨z, hz, hmin⟩ := hwf S (fun x hx => ((hS x).1 hx).1) ⟨x₀, (hS x₀).2 ⟨hx₀, hx₀'⟩⟩
  obtain ⟨hzX, hzne⟩ := (hS z).1 hz
  refine hzne ?_
  ext ξ
  rw [(h.2.2 z hzX).2, (h'.2.2 z (hX z hzX)).2]
  have heq : ∀ y ∈ X, ⟨y, z⟩ₖ ∈ E → ρ ‘ y = ρ' ‘ y := fun y hy hyz => by
    by_contra hcon
    exact hmin y ((hS y).2 ⟨hy, hcon⟩) hyz
  constructor
  · rintro ⟨y, hy, hyz, hξ⟩
    have := (hE z hzX y).2 ⟨hy, hyz⟩
    exact ⟨y, this.1, this.2, heq y hy hyz ▸ hξ⟩
  · rintro ⟨y, hy, hyz, hξ⟩
    have := (hE z hzX y).1 ⟨hy, hyz⟩
    exact ⟨y, this.1, this.2, (heq y this.1 this.2).symm ▸ hξ⟩

/-- The rank strictly increases along the relation. -/
lemma IsRankFunction.lt {X E ρ x y : M} (h : IsRankFunction X E ρ) (hx : x ∈ X) (hy : y ∈ X)
    (hyx : ⟨y, x⟩ₖ ∈ E) : ρ ‘ y ∈ ρ ‘ x :=
  ((h.2.2 x hx).2 _).2 ⟨y, hy, hyx, mem_succ_self _⟩

end ADPlus
