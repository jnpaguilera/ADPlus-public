import ADPlus.NonselfdualSet

/-!
# Norms with levels in the class

`IsAdd K κ`: `κ` is the least length of a union of members
of `K` outside `K`. `KRep K κ φ X`: the function `φ : X → κ` has all its levels `lev φ α` in `K`.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {K : Set M}

lemma mem_of_sub_mem {a b κ : M} (hκ : IsOrdinal κ) (ha : IsOrdinal a) (hb : b ∈ κ) (h : a ⊆ b) :
    a ∈ κ := by
  have : IsOrdinal b := .of_mem hb
  rcases IsOrdinal.subset_iff.1 h with rfl | h
  exacts [hb, hκ.transitive _ hb _ h]

/-- `U` is the union of the sets `C(α)`, `α ∈ δ`, which are sets of reals in `K`. -/
def KFam (K : Set M) (δ C U : M) : Prop :=
  (∀ α ∈ δ, C ‘ α ⊆ (ω : M) ^ (ω : M) ∧ C ‘ α ∈ K) ∧ ∀ x, x ∈ U ↔ ∃ α ∈ δ, x ∈ C ‘ α

/-- `κ` is the least ordinal such that `K` is not closed under unions of families of length `κ`. -/
structure IsAdd (K : Set M) (κ : M) : Prop where
  ord : IsOrdinal κ
  small : ∀ δ ∈ κ, ∀ C U, KFam K δ C U → U ∈ K
  fam : ∃ C U, KFam K κ C U ∧ U ∉ K

lemma IsCutClass.exists_isAdd (hK : IsCutClass K) (hM : M ⊨ ZF) {B : M}
    (hB : IsInfBorel ((ω : M) ^ (ω : M)) B) (hBK : B ∉ K) : ∃ κ, IsAdd K κ := by
  have hKd := hK.definable
  obtain ⟨κ, C, U, hκ, h₁, h₂, h₃⟩ := hK.exists_family hM hB hBK
  obtain ⟨κ, ⟨hκ, ⟨C, U, h, hU⟩, hmin⟩, -⟩ := exists_least_ordinal
    (fun κ => ∃ C U, KFam K κ C U ∧ U ∉ K) (by unfold KFam; clear * - hKd; definability)
    ⟨κ, hκ, C, U, ⟨h₁, h₂⟩, h₃⟩
  exact ⟨κ, hκ, fun δ hδ C U h => by by_contra h'; exact hmin δ hδ ⟨C, U, h, h'⟩, C, U, h, hU⟩

/-- The set of points of norm at most `α`. -/
noncomputable def lev (φ α : M) : M := {x ∈ domain φ ; φ ‘ x ∈ succ α}
lemma mem_lev_iff {φ α x : M} : x ∈ lev φ α ↔ x ∈ domain φ ∧ φ ‘ x ∈ succ α := by
  simp only [lev, mem_sep_iff]
instance lev_kdefinable {K : Set M} : KFun₂ K (lev : M → M → M) := by
  refine KFun.of_mem ?_
  have : KDef₃ K fun x φ α : M => x ∈ domain φ ∧ φ ‘ x ∈ succ α := by kdefinability
  exact this.of_iff fun v => mem_lev_iff
instance lev_definable : ℒₛₑₜ-function₂[M] lev := KDef.definable (K := (∅ : Set M)) inferInstance

/-- **Representations by norms** replace increasing families: `φ : X → κ`, and the set of points of
norm at most `α` is in `K` for each `α < κ`. -/
structure KRep (K : Set M) (κ φ X : M) : Prop where
  fn : φ ∈ κ ^ X
  sub : X ⊆ (ω : M) ^ (ω : M)
  mem : ∀ α ∈ κ, lev φ α ∈ K

section
variable {κ φ X : M} (hκ : IsAdd K κ)
include hκ

/-- Every union of `κ` sets in `K` has a representation. -/
theorem IsAdd.exists_rep {C U : M} (h : KFam K κ C U) (hU : ∀ α ∈ κ, succ α ∈ κ) :
    ∃ φ, KRep K κ φ U := by
  have := hκ.ord
  -- `φ(x)` is the least `α` with `x ∈ C(α)`
  obtain ⟨φ, hφ⟩ := separation_exists (U ×ˢ κ) (fun p => kpair.π₁ p ∈ C ‘ (kpair.π₂ p) ∧
    ∀ β ∈ kpair.π₂ p, kpair.π₁ p ∉ C ‘ β) (by clear * -; definability)
  have hφ' : ∀ x α, ⟨x, α⟩ₖ ∈ φ ↔ (x ∈ U ∧ α ∈ κ) ∧ x ∈ C ‘ α ∧ ∀ β ∈ α, x ∉ C ‘ β := fun x α => by
    rw [hφ, kpair_mem_iff]; simp
  have hf : φ ∈ κ ^ U := mem_function.intro (fun p hp => ((hφ p).1 hp).1) fun x hx => by
    obtain ⟨α, hα, hxα⟩ := (h.2 x).1 hx
    obtain ⟨β, ⟨hβo, ⟨hβ, hxβ⟩, hmin⟩, -⟩ := exists_least_ordinal (fun α => α ∈ κ ∧ x ∈ C ‘ α)
      (by clear * -; definability) ⟨α, .of_mem hα, hα, hxα⟩
    have hβm : ∀ γ ∈ β, x ∉ C ‘ γ := fun γ hγ h' =>
      hmin γ hγ ⟨hκ.ord.transitive _ hβ _ hγ, h'⟩
    refine ⟨β, (hφ' _ _).2 ⟨⟨hx, hβ⟩, hxβ, hβm⟩, fun γ hγ => ?_⟩
    obtain ⟨⟨-, hγκ⟩, h₁, h₂⟩ := (hφ' _ _).1 hγ
    have : IsOrdinal γ := .of_mem hγκ
    rcases IsOrdinal.mem_trichotomy (α := γ) (β := β) with h' | h' | h'
    exacts [absurd h₁ (hβm γ h'), h', absurd hxβ (h₂ β h')]
  have hdom := domain_eq_of_mem_function hf
  refine ⟨φ, hf, fun x hx => ?_, fun α hα => hκ.small _ (hU α hα) C _ ⟨fun β hβ => h.1 β
    (hκ.ord.transitive _ (hU α hα) _ hβ), fun x => ?_⟩⟩
  · obtain ⟨α, hα, hxα⟩ := (h.2 x).1 hx; exact (h.1 α hα).1 x hxα
  · rw [mem_lev_iff, hdom]
    constructor
    · rintro ⟨hx, h'⟩; exact ⟨_, h', ((hφ' _ _).1 (kpair_value_mem hf hx)).2.1⟩
    · rintro ⟨β, hβ, hxβ⟩
      have hβκ := hκ.ord.transitive _ (hU α hα) _ hβ
      have hx : x ∈ U := (h.2 x).2 ⟨β, hβκ, hxβ⟩
      refine ⟨hx, ?_⟩
      have h₂ := ((hφ' _ _).1 (kpair_value_mem hf hx)).2.2
      have hsα : IsOrdinal (succ α) := .of_mem (hU α hα)
      have : IsOrdinal β := .of_mem hβκ
      have : IsOrdinal (φ ‘ x) := .of_mem (value_mem hf hx)
      rcases IsOrdinal.mem_trichotomy (α := φ ‘ x) (β := β) with h' | h' | h'
      exacts [hsα.transitive _ hβ _ h', h' ▸ hβ, absurd hxβ (h₂ β h')]

variable (hφ : KRep K κ φ X) (hK : IsCutClass K)
include hφ

omit hκ in
lemma KRep.mem_lev {α x : M} : x ∈ lev φ α ↔ x ∈ X ∧ φ ‘ x ∈ succ α := by
  rw [mem_lev_iff, domain_eq_of_mem_function hφ.fn]

/-- `{x : φ(x) < α} ∈ K` for `α < κ`. -/
lemma KRep.lt_mem {α U : M} (hα : α ∈ κ) (hU : ∀ x, x ∈ U ↔ x ∈ X ∧ φ ‘ x ∈ α) : U ∈ K := by
  have := hκ.ord
  have hαo : IsOrdinal α := .of_mem hα
  obtain ⟨C, hC⟩ := exists_graph' α (fun β => lev φ β) (by clear * -; definability)
  refine hκ.small α hα C U ⟨fun β hβ => ?_, fun x => ?_⟩
  · rw [hC β hβ]
    exact ⟨fun x hx => hφ.sub x (hφ.mem_lev.1 hx).1, hφ.mem β (hκ.ord.transitive _ hα _ hβ)⟩
  · rw [hU]
    constructor
    · rintro ⟨hx, h⟩; exact ⟨_, h, by rw [hC _ h]; exact hφ.mem_lev.2 ⟨hx, mem_succ_self _⟩⟩
    · rintro ⟨β, hβ, hx⟩
      rw [hC β hβ] at hx
      obtain ⟨hx, h⟩ := hφ.mem_lev.1 hx
      refine ⟨hx, ?_⟩
      rcases mem_succ_iff.1 h with h | h
      exacts [h ▸ hβ, hαo.transitive _ hβ _ h]

/-- If `X ∉ K`, then `κ` is a limit ordinal. -/
lemma KRep.limit (hX : X ∉ K) {α : M} (hα : α ∈ κ) : succ α ∈ κ := by
  have := hκ.ord
  have hαo : IsOrdinal α := .of_mem hα
  have := hαo.succ
  rcases IsOrdinal.mem_trichotomy (α := succ α) (β := κ) with h | h | h
  · exact h
  · refine absurd ?_ hX
    have : lev φ α = X := by
      ext x; rw [hφ.mem_lev]
      exact ⟨fun h => h.1, fun hx => ⟨hx, h ▸ value_mem hφ.fn hx⟩⟩
    exact this ▸ hφ.mem α hα
  · rcases mem_succ_iff.1 h with h | h
    exacts [absurd (h ▸ hα) (mem_irrefl _), absurd h (mem_asymm hα)]

/-- **Normal form.** If `X ∉ K`, the norm can be taken onto `κ`. The sets `lev` only grow, so that a
bounded representation remains bounded. -/
theorem KRep.exists_onto (hX : X ∉ K) : ∃ ψ, KRep K κ ψ X ∧ (∀ α ∈ κ, ∃ x ∈ X, ψ ‘ x = α) ∧
    ∀ α ∈ κ, lev φ α ⊆ lev ψ α := by
  have := hκ.ord
  have hφo : ∀ x ∈ X, IsOrdinal (φ ‘ x) := fun x hx => .of_mem (value_mem hφ.fn hx)
  -- the set of values and its rank function
  obtain ⟨R, hR⟩ := separation_exists κ (fun ξ => ∃ x ∈ X, φ ‘ x = ξ) (by clear * -; definability)
  have hRo : ∀ ξ ∈ R, IsOrdinal ξ := fun ξ hξ => .of_mem ((hR ξ).1 hξ).1
  have hφR : ∀ x ∈ X, φ ‘ x ∈ R := fun x hx => (hR _).2 ⟨value_mem hφ.fn hx, x, hx, rfl⟩
  obtain ⟨E, hE⟩ := separation_exists (R ×ˢ R) (fun p => kpair.π₁ p ∈ kpair.π₂ p)
    (by clear * -; definability)
  have hE' : ∀ η ξ, ⟨η, ξ⟩ₖ ∈ E ↔ (η ∈ R ∧ ξ ∈ R) ∧ η ∈ ξ := fun η ξ => by
    rw [hE, kpair_mem_iff]; simp
  have hwf : WellFoundedOn R E := fun S hS hne => by
    obtain ⟨z, hz, h⟩ := exists_least_value (S := S) (fun x => x) (by definability)
      (fun x hx => hRo x (hS x hx)) hne
    exact ⟨z, hz, fun y hy h' => h y hy ((hE' _ _).1 h').2⟩
  obtain ⟨g, hg⟩ := exists_rank hwf
  have hgo : ∀ ξ ∈ R, IsOrdinal (g ‘ ξ) := fun ξ hξ => (hg.2.2 ξ hξ).1
  have hgle : ∀ ξ ∈ R, g ‘ ξ ⊆ ξ := by
    by_contra! hcon
    obtain ⟨ξ₀, hξ₀, h₀⟩ := hcon
    obtain ⟨S, hS⟩ := separation_exists R (fun ξ => ¬ g ‘ ξ ⊆ ξ) (by clear * -; definability)
    obtain ⟨ξ, hξ, hmin⟩ := exists_least_value (S := S) (fun x => x) (by definability)
      (fun x hx => hRo x ((hS x).1 hx).1) ⟨ξ₀, (hS _).2 ⟨hξ₀, h₀⟩⟩
    obtain ⟨hξR, hξ⟩ := (hS ξ).1 hξ
    refine hξ fun ζ hζ => ?_
    obtain ⟨η, hη, hηξ, hζη⟩ := ((hg.2.2 ξ hξR).2 ζ).1 hζ
    have hηξ := ((hE' _ _).1 hηξ).2
    have hgη : g ‘ η ⊆ η := by by_contra h; exact hmin η ((hS η).2 ⟨hη, h⟩) hηξ
    have := hRo ξ hξR
    have := hRo η hη
    rcases mem_succ_iff.1 hζη with rfl | h
    · exact mem_of_sub_mem (hRo ξ hξR) (hgo η hη) hηξ hgη
    · exact IsOrdinal.toIsTransitive.transitive _ hηξ _ (hgη _ h)
  have hglt : ∀ ξ ∈ R, ∀ η ∈ R, η ∈ ξ → g ‘ η ∈ g ‘ ξ := fun ξ hξ η hη h =>
    hg.lt hξ hη ((hE' _ _).2 ⟨⟨hη, hξ⟩, h⟩)
  have hord : ∀ ξ ∈ R, ∀ η ∈ R, g ‘ η ∈ succ (g ‘ ξ) ↔ η ∈ succ ξ := fun ξ hξ η hη => by
    have := hRo ξ hξ; have := hRo η hη
    rw [mem_succ_iff, mem_succ_iff]
    rcases IsOrdinal.mem_trichotomy (α := η) (β := ξ) with h | rfl | h
    · simp [h, hglt ξ hξ η hη h]
    · simp
    · have h' := hglt η hη ξ hξ h
      constructor
      · rintro (h₁ | h₁)
        exacts [absurd (h₁ ▸ h') (mem_irrefl _), absurd h₁ (mem_asymm h')]
      · rintro (rfl | h₁)
        exacts [.inl rfl, absurd h₁ (mem_asymm h)]
  -- the new norm
  have hψm : ∀ x ∈ X, g ‘ (φ ‘ x) ∈ κ := fun x hx => by
    exact mem_of_sub_mem hκ.ord (hgo _ (hφR x hx)) (value_mem hφ.fn hx) (hgle _ (hφR x hx))
  obtain ⟨ψ, hψ, hψr⟩ := exists_graph (X := X) (Y := κ) (fun x => g ‘ (φ ‘ x))
    (by clear * -; definability) hψm
  have hψv : ∀ x ∈ X, ψ ‘ x = g ‘ (φ ‘ x) := fun x hx => value_eq hψ ((hψr _ _).2 ⟨hx, rfl⟩)
  have hlv : ∀ α x, x ∈ lev ψ α ↔ x ∈ X ∧ g ‘ (φ ‘ x) ∈ succ α := fun α x => by
    rw [mem_lev_iff, domain_eq_of_mem_function hψ]
    exact and_congr_right fun hx => by rw [hψv x hx]
  have hlev : ∀ ξ ∈ R, lev ψ (g ‘ ξ) = lev φ ξ := fun ξ hξ => by
    ext x; rw [hlv, hφ.mem_lev]
    exact and_congr_right fun hx => hord ξ hξ _ (hφR x hx)
  have hγo := hg.isOrdinal_range hwf
  have hgf : g ∈ range g ^ R := hg.2.1 ▸ hg.1.mem_function
  have hγ : ∀ β ∈ range g, ∃ ξ ∈ R, g ‘ ξ = β := fun β hβ => by
    obtain ⟨ξ, hξ⟩ := mem_range_iff.1 hβ
    exact ⟨ξ, (mem_of_mem_functions hgf hξ).1, value_eq hgf hξ⟩
  have hκγ : κ ⊆ range g := by
    rcases IsOrdinal.mem_trichotomy (α := range g) (β := κ) with h | h | h
    · -- a shorter family has the union `X`
      refine absurd ?_ hX
      obtain ⟨C, hC⟩ := exists_graph' (range g) (fun β => lev ψ β) (by clear * -; definability)
      refine hκ.small _ h C X ⟨fun β hβ => ?_, fun x => ⟨fun hx => ?_, ?_⟩⟩
      · obtain ⟨ξ, hξ, rfl⟩ := hγ β hβ
        rw [hC _ hβ, hlev ξ hξ]
        exact ⟨fun x hx => hφ.sub x (hφ.mem_lev.1 hx).1, hφ.mem ξ ((hR ξ).1 hξ).1⟩
      · have hm := value_mem hgf (hφR x hx)
        exact ⟨_, hm, by rw [hC _ hm, hlv]; exact ⟨hx, mem_succ_self _⟩⟩
      · rintro ⟨β, hβ, hx⟩; rw [hC β hβ, hlv] at hx; exact hx.1
    · exact h ▸ subset_refl _
    · exact hγo.transitive _ h
  refine ⟨ψ, ⟨hψ, hφ.sub, fun α hα => ?_⟩, fun α hα => ?_, fun α hα x hx => ?_⟩
  · obtain ⟨ξ, hξ, rfl⟩ := hγ α (hκγ α hα)
    rw [hlev ξ hξ]; exact hφ.mem ξ ((hR ξ).1 hξ).1
  · obtain ⟨ξ, hξ, rfl⟩ := hγ α (hκγ α hα)
    obtain ⟨x, hx, rfl⟩ := ((hR ξ).1 hξ).2
    exact ⟨x, hx, hψv x hx⟩
  · obtain ⟨hx, h⟩ := hφ.mem_lev.1 hx
    have hαo : IsOrdinal α := .of_mem hα
    exact (hlv α x).2 ⟨hx, mem_of_sub_mem hαo.succ (hgo _ (hφR x hx)) h (hgle _ (hφR x hx))⟩

/-- The relation `φ(y) < φ(z) ≤ α`, as a set of reals, is in `K`. -/
lemma KRep.rel_mem (hK : IsCutClass K) (hX : X ∉ K) {α j P : M} (hα : α ∈ κ) (hjK : j ∈ K)
    (hP : ∀ x, x ∈ P ↔ x ∈ (ω : M) ^ (ω : M) ∧ nth j x 0 ∈ lev φ α ∧ nth j x 1 ∈ lev φ α ∧
      φ ‘ (nth j x 0) ∈ φ ‘ (nth j x 1)) : P ∈ K := by
  have := hκ.ord
  have hαo : IsOrdinal α := .of_mem hα
  have hαs : ∀ β ∈ succ α, β ∈ κ := fun β hβ => by
    rcases mem_succ_iff.1 hβ with rfl | hβ
    exacts [hα, hκ.ord.transitive _ hα _ hβ]
  have hL : ∀ x, x ∈ lev φ α ↔ x ∈ X ∧ φ ‘ x ∈ succ α := fun x => hφ.mem_lev
  -- a union over the value of `φ(z)`
  have hv : ∀ x ∈ P, nth j x 0 ∈ X ∧ nth j x 1 ∈ X := fun x hx =>
    ⟨((hL _).1 ((hP x).1 hx).2.1).1, ((hL _).1 ((hP x).1 hx).2.2.1).1⟩
  obtain ⟨C, hC⟩ := separation_exists (succ α ×ˢ P)
      (fun p => φ ‘ (nth j (kpair.π₂ p) 1) = kpair.π₁ p)
    (by clear * -; definability)
  obtain ⟨C', hC'⟩ := exists_graph' (succ α) (sec C) (by clear * -; definability)
  have hCs : ∀ β ∈ succ α, ∀ x, x ∈ C' ‘ β ↔ x ∈ P ∧ φ ‘ (nth j x 1) = β := fun β hβ x => by
    rw [hC' β hβ, mem_sec_iff, hC, kpair_mem_iff]
    simp only [kpair.π₁_kpair, kpair.π₂_kpair]
    exact ⟨fun h => ⟨h.2.1.2, h.2.2⟩, fun h => ⟨((hP x).1 h.1).1, ⟨hβ, h.1⟩, h.2⟩⟩
  refine hκ.small _ (hφ.limit hκ hX hα) C' P ⟨fun β hβ => ⟨fun x hx =>
    ((hP x).1 ((hCs β hβ x).1 hx).1).1, ?_⟩, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · obtain ⟨T, hT⟩ := separation_exists X (fun x => φ ‘ x ∈ β) (by clear * -; definability)
    have hTK := hφ.lt_mem hκ (hαs β hβ) hT
    have hBK := hφ.mem β (hαs β hβ)
    have hB : ∀ x, x ∈ lev φ β ↔ x ∈ X ∧ φ ‘ x ∈ succ β := fun x => hφ.mem_lev
    generalize lev φ β = B at hBK hB
    have key : ∀ x, x ∈ C' ‘ β ↔ x ∈ (ω : M) ^ (ω : M) ∧ nth j x 0 ∈ T ∧ nth j x 1 ∈ B ∧
        nth j x 1 ∉ T := fun x => by
      rw [hCs β hβ, hP, hL, hL, hB, hT, hT]
      have hso : IsOrdinal (succ α) := hαo.succ
      constructor
      · rintro ⟨⟨h₁, h₂, h₃, h₄⟩, h₅⟩
        rw [h₅] at h₄ ⊢
        exact ⟨h₁, ⟨h₂.1, h₄⟩, ⟨h₃.1, mem_succ_self _⟩, fun h => mem_irrefl _ h.2⟩
      · rintro ⟨h₁, h₂, h₃, h₄⟩
        have h₅ := (mem_succ_iff.1 h₃.2).resolve_right fun h => h₄ ⟨h₃.1, h⟩
        exact ⟨⟨h₁, ⟨h₂.1, hso.transitive _ hβ _ h₂.2⟩, ⟨h₃.1, h₅ ▸ hβ⟩, h₅ ▸ h₂.2⟩, h₅⟩
    exact hK.closed.mem_of_unique (P := fun A => ∀ x, x ∈ A ↔ x ∈ (ω : M) ^ (ω : M) ∧
      nth j x 0 ∈ T ∧ nth j x 1 ∈ B ∧ nth j x 1 ∉ T) (by clear * - hTK hBK hjK; kdefinability)
      key fun A' h' => by ext x; rw [h', key]
  · have h₁ := ((hL _).1 ((hP x).1 hx).2.2.1).2
    exact ⟨_, h₁, (hCs _ h₁ x).2 ⟨hx, rfl⟩⟩
  · rintro ⟨β, hβ, hx⟩; exact ((hCs β hβ x).1 hx).1

/-- The restriction of a norm onto `κ` to one of its levels is in `K`. Neither `AD` nor `κ ≤ lam` is
needed. -/
theorem KRep.restrict_mem (hK : IsCutClass K) (hX : X ∉ K) (hon : ∀ α ∈ κ, ∃ x ∈ X, φ ‘ x = α)
    {α : M} (hα : α ∈ κ) :
    φ ↾ (lev φ α) ∈ K := by
  classical
  have := hκ.ord
  have hαo : IsOrdinal α := .of_mem hα
  obtain ⟨j, hjK, hj⟩ := hK.coding
  have hαs : ∀ β ∈ succ α, β ∈ κ := fun β hβ => by
    rcases mem_succ_iff.1 hβ with rfl | hβ
    exacts [hα, hκ.ord.transitive _ hα _ hβ]
  let L : M := lev φ α
  have hLK : L ∈ K := hφ.mem α hα
  have hL : ∀ x, x ∈ L ↔ x ∈ X ∧ φ ‘ x ∈ succ α := fun x => hφ.mem_lev
  -- the relation `φ(y) < φ(z)` on `L`, as a set of reals
  obtain ⟨P, hP⟩ := separation_exists ((ω : M) ^ (ω : M)) (fun x => nth j x 0 ∈ L ∧ nth j x 1 ∈ L ∧
    φ ‘ (nth j x 0) ∈ φ ‘ (nth j x 1)) (by clear * -; definability)
  have hPK : P ∈ K := hφ.rel_mem hκ hK hX hα hjK hP
  obtain ⟨E, hEK, hE⟩ := hK.closed.sep_mem (A := L ×ˢ L) (P := fun p => ∃ x ∈ P,
    p = ⟨nth j x 0, nth j x 1⟩ₖ) (by clear * - hPK hjK; kdefinability) (hK.closed.prod_mem hLK hLK)
  have hLR : ∀ x ∈ L, x ∈ (ω : M) ^ (ω : M) := fun x hx => hφ.sub x ((hL x).1 hx).1
  have hfn : φ ↾ L ∈ succ α ^ L := by
    refine mem_function_of_values (IsFunction.of_mem (restrict_mem_function' hφ.fn fun x hx =>
      ((hL x).1 hx).1)) (domain_eq_of_mem_function (restrict_mem_function' hφ.fn fun x hx =>
      ((hL x).1 hx).1)) fun x hx => ?_
    rw [value_restrict' hφ.fn (fun x hx => ((hL x).1 hx).1) hx]; exact ((hL x).1 hx).2
  have hv : ∀ x ∈ L, (φ ↾ L) ‘ x = φ ‘ x := fun x hx =>
    value_restrict' hφ.fn (fun x hx => ((hL x).1 hx).1) hx
  obtain ⟨hr, hwf⟩ := surj_isRank (E := E) hαo.succ hfn (fun β hβ => by
    obtain ⟨x, hx, rfl⟩ := hon β (hαs β hβ)
    have hxL := (hL x).2 ⟨hx, hβ⟩
    exact ⟨x, hxL, hv x hxL⟩) fun y x => by
      rw [hE, kpair_mem_iff]
      refine and_congr_right fun ⟨hy, hx⟩ => ?_
      rw [hv x hx, hv y hy]
      constructor
      · rintro ⟨w, hw, h⟩
        obtain ⟨rfl, rfl⟩ := kpair_iff.1 h; exact ((hP w).1 hw).2.2.2
      · intro h
        obtain ⟨w, hw, h₀, h₁, -⟩ := exists_code₃ hj (hLR y hy) (hLR x hx) (hLR x hx)
        exact ⟨w, (hP w).2 ⟨hw, h₀ ▸ hy, h₁ ▸ hx, by rwa [h₀, h₁]⟩, by rw [h₀, h₁]⟩
  exact hK.closed.mem_of_unique (P := fun g => IsRankFunction L E g) (by kdefinability) hr
    fun g' h' => fun_ext_value h'.1 hr.1 (h'.2.1.trans hr.2.1.symm) fun x hx =>
      h'.eq hwf hr (subset_refl _) (fun _ _ _ => Iff.rfl) x (h'.2.1 ▸ hx)

/-- `κ` is uncountably cofinal, in the form used for the traces and for the relations `L_x`.
-/
theorem IsAdd.uncountableCof {ρ lam : M} (h : IsCut K ρ lam) (hK : IsCutClass K) (hM : M ⊨ ZF)
    (hAD : AD M) (hDC : DCReal M) (hcf : UncountableCof lam) (hX : X ∉ K) : UncountableCof κ := by
  have := hκ.ord
  intro f hf
  by_contra! hcon
  refine hX (h.iUnion_mem hK hM hAD hDC hcf (fun n => lev φ (f ‘ n)) (by clear * -; definability)
    (fun n hn => ⟨fun x hx => hφ.sub x (hφ.mem_lev.1 hx).1, hφ.mem _ (hf n hn)⟩) fun x =>
      ⟨fun hx => ?_, fun ⟨n, _, hx⟩ => (hφ.mem_lev.1 hx).1⟩)
  obtain ⟨n, hn, h'⟩ := hcon _ (hφ.limit hκ hX (value_mem hφ.fn hx))
  have h₁ : IsOrdinal (f ‘ n) := .of_mem (hf n hn)
  have h₂ : IsOrdinal (φ ‘ x) := .of_mem (value_mem hφ.fn hx)
  refine ⟨n, hn, hφ.mem_lev.2 ⟨hx, ?_⟩⟩
  rcases IsOrdinal.mem_trichotomy (α := φ ‘ x) (β := f ‘ n) with h₃ | h₃ | h₃
  exacts [mem_succ_iff.2 (.inr h₃), mem_succ_iff.2 (.inl h₃), absurd (mem_succ_iff.2 (.inr h₃)) h']

end
end ADPlus
