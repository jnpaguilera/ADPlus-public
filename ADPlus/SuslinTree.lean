import ADPlus.RelationCodes

/-!
# Suslin representations from continuous tests

`v` codes a relation on `lam` (`InCode`). It is illfounded (`Ill`) if there is an infinite
descending sequence. If `Ψ(z)` is a real depending on `z` such that for all `ξ, η < lam` the test
`(ξ, η) ∈` (the relation coded by `Ψ(z)`) is locally constant in `z`, then the set of all `z` for
which the relation coded by `Ψ(z)` is illfounded is `lam`-Suslin (`isSuslinAt_of_tests`). This is
the first case of the game argument. -/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The relation on `lam` coded by `v` has an infinite descending sequence. -/
def Ill (u lam v : M) : Prop := ∃ f ∈ lam ^ (ω : M), ∀ n ∈ (ω : M), InCode u v (f ‘ (succ n))
    (f ‘ n)

instance Ill.kdefinable {K : Set M} : KDef₃ K (Ill : M → M → M → Prop) :=
    by unfold Ill; kdefinability

instance Ill.definable : ℒₛₑₜ-relation₃[M] Ill := KDef.definable (K := (∅ : Set M)) inferInstance

theorem isSuslinAt_of_tests {u lam C : M} (Ψ : M → M) (hΨ : ℒₛₑₜ-function₁ Ψ)
    (hC : ∀ z, z ∈ C ↔ z ∈ (ω : M) ^ (ω : M) ∧ Ill u lam (Ψ z))
    (hloc : ∀ ξ ∈ lam, ∀ η ∈ lam, ∀ z ∈ (ω : M) ^ (ω : M), ∃ k ∈ (ω : M), ∀ z' ∈ (ω : M) ^ (ω : M),
        z' ↾ k = z ↾ k →
      (InCode u (Ψ z) ξ η ↔ InCode u (Ψ z') ξ η)) : IsSuslinAt ((ω : M) ^ (ω : M)) C lam := by
  obtain ⟨T, hT⟩ := separation_exists (finSeq (ω : M) ×ˢ finSeq lam) (fun q => ∀ m ∈ (ω : M),
    succ m ∈ domain (kpair.π₂ q) → ∃ z ∈ (ω : M) ^ (ω : M), kpair.π₁ q ⊆ z ∧
      InCode u (Ψ z) ((kpair.π₂ q) ‘ (succ m)) ((kpair.π₂ q) ‘ m)) (by clear * - hΨ; definability)
  have hT' : ∀ z ∈ (ω : M) ^ (ω : M), ∀ f ∈ lam ^ (ω : M), ∀ n ∈ (ω : M),
      (⟨z ↾ n, f ↾ n⟩ₖ ∈ T ↔ ∀ m ∈ (ω : M), succ m ∈ n →
      ∃ z' ∈ (ω : M) ^ (ω : M), z ↾ n ⊆ z' ∧ InCode u (Ψ z') (f ‘ (succ m)) (f ‘ m)) :=
          fun z hz f hf n hn => by
    rw [hT, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair, domain_restrict_of_play hf hn]
    have := IsOrdinal.nat hn
    have hv : ∀ m, succ m ∈ n → (f ↾ n) ‘ (succ m) = f ‘ (succ m) ∧ (f ↾ n) ‘ m = f ‘ m :=
        fun m hm =>
      ⟨value_restrict hf hn hm, value_restrict hf hn (this.transitive _ hm _ (by simp))⟩
    constructor
    · rintro ⟨-, h⟩ m hm hmn
      have := h m hm hmn
      rwa [(hv m hmn).1, (hv m hmn).2] at this
    · refine fun h => ⟨⟨restrict_mem_finSeq hz hn, restrict_mem_finSeq hf hn⟩, fun m hm hmn => ?_⟩
      rw [(hv m hmn).1, (hv m hmn).2]; exact h m hm hmn
  refine ⟨ω, T, isOmega_iff.2 rfl, fun z => ?_⟩
  rw [mem_iff_mem, mem_iff_mem, hC]
  refine and_congr_right fun hz => ?_
  constructor
  · rintro ⟨f, hf, hfs⟩
    refine ⟨f, isFunc_iff.2 hf, fun n hn => ?_⟩
    have hn := mem_iff_mem.1 hn
    exact ⟨z ↾ n, f ↾ n, _, isRestr_iff.2 rfl, isRestr_iff.2 rfl, isOPair_iff.2 rfl, mem_iff_mem.2
      ((hT' z hz f hf n hn).2 fun m hm _ => ⟨z, hz, restrict_subset _ _, hfs m hm⟩)⟩
  · rintro ⟨f, hf, h⟩
    have hf := isFunc_iff.1 hf
    refine ⟨f, hf, fun m hm => ?_⟩
    have hsm := ω_succ_closed hm
    obtain ⟨k, hk, hkz⟩ := hloc _ (value_mem hf hsm) _ (value_mem hf hm) z hz
    obtain ⟨n, hn, hkn, hmn⟩ := exists_nat_max hk (ω_succ_closed hsm)
    obtain ⟨s, t, q, hs, ht, hq, hqT⟩ := h n (mem_iff_mem.2 hn)
    obtain rfl := isRestr_iff.1 hs
    obtain rfl := isRestr_iff.1 ht
    obtain rfl := isOPair_iff.1 hq
    obtain ⟨z', hz', hzz, hin⟩ := (hT' z hz f hf n hn).1 (mem_iff_mem.1 hqT) m hm (hmn _ (by simp))
    refine (hkz z' hz' ?_).2 hin
    refine (subset_iff_restrict (restrict_mem_function hz hk) hz' hk).1 (subset_trans ?_ hzz)
    intro y hy
    obtain ⟨i, hi, l, -, rfl⟩ :=
      mem_prod_iff.1 (subset_prod_of_mem_function (restrict_mem_function hz hk) y hy)
    exact kpair_mem_restrict_iff.2 ⟨(kpair_mem_restrict_iff.1 hy).1, hkn i hi⟩

/-! ### A wellfounded relation with too many ranks -/

/-- The range of a rank function is an ordinal. -/
lemma isOrdinal_range_rank {X E rk : M} (h : IsRankFunction X E rk) : IsOrdinal (range rk) := by
  have hf : rk ∈ range rk ^ X := h.2.1 ▸ h.1.mem_function
  have hmem : ∀ x ∈ X, rk ‘ x ∈ range rk := fun x hx => value_mem hf hx
  have hex : ∀ α ∈ range rk, ∃ x ∈ X, rk ‘ x = α := fun α hα => by
    obtain ⟨x, hx⟩ := mem_range_iff.1 hα
    exact ⟨x, (mem_of_mem_functions hf hx).1, value_eq hf hx⟩
  have ho : ∀ x ∈ X, IsOrdinal (rk ‘ x) := fun x hx => (h.2.2 x hx).1
  -- values below a rank are ranks
  have key : ∀ x ∈ X, ∀ ξ ∈ rk ‘ x, ξ ∈ range rk := by
    by_contra! hcon
    obtain ⟨x₀, hx₀, ξ₀, hξ₀, hn₀⟩ := hcon
    obtain ⟨S, hS⟩ := separation_exists X (fun x => ∃ ξ ∈ rk ‘ x, ξ ∉ range rk)
        (by clear * -; definability)
    obtain ⟨x, hx, hmin⟩ := exists_least_value (S := S) (fun x => rk ‘ x)
        (by clear * -; definability)
      (fun x hx => ho x ((hS x).1 hx).1) ⟨x₀, (hS _).2 ⟨hx₀, ξ₀, hξ₀, hn₀⟩⟩
    obtain ⟨hxX, ξ, hξ, hn⟩ := (hS x).1 hx
    obtain ⟨y, hy, hyx, hξy⟩ := ((h.2.2 x hxX).2 ξ).1 hξ
    rcases mem_succ_iff.1 hξy with rfl | hξy
    · exact hn (hmem y hy)
    · exact hmin y ((hS y).2 ⟨hy, ξ, hξy, hn⟩) (h.lt hxX hy hyx)
  refine IsOrdinal.of_transitive_of_isOrdinal ⟨fun α hα ξ hξ => ?_⟩ fun α hα => ?_
  · obtain ⟨x, hx, rfl⟩ := hex α hα; exact key x hx ξ hξ
  · obtain ⟨x, hx, rfl⟩ := hex α hα; exact ho x hx

/-! The injection `i` of the ordinal `θ` into `lam` is changed to one of `θ + 1`: the top goes to
`0`. -/

/-- `ξ` is the label of `β ≤ θ`. -/
def Label (θ i β ξ : M) : Prop := (β = θ ∧ ξ = 0) ∨ (β ∈ θ ∧ ξ = succ (i ‘ β))

instance Label.definable : ℒₛₑₜ-relation₄[M] Label := by unfold Label; definability

namespace Label

variable {θ i lam : M}

lemma total (h0 : (0 : M) ∈ lam) (hs : ∀ α ∈ lam, succ α ∈ lam) (hi : ∀ α ∈ θ, i ‘ α ∈ lam) {β : M}
    (hβ : β ∈ succ θ) :
    ∃ ξ ∈ lam, Label θ i β ξ := by
  rcases mem_succ_iff.1 hβ with rfl | hβ
  · exact ⟨0, h0, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨_, hs _ (hi β hβ), .inr ⟨hβ, rfl⟩⟩

lemma injective (hi : ∀ α ∈ θ, ∀ β ∈ θ, i ‘ α = i ‘ β → α = β) {α β ξ : M} (h : Label θ i α ξ)
    (h' : Label θ i β ξ) :
    α = β := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hα, rfl⟩ <;> rcases h' with ⟨rfl, h'⟩ | ⟨hβ, h'⟩
  · rfl
  · exact absurd h'.symm (succ_ne_zero _)
  · exact absurd h' (succ_ne_zero _)
  · exact hi α hα β hβ (succ_inj.1 h')

end Label

/-- The order of the labels. -/
def LabelLT (θ i ξ η : M) : Prop := ∃ α ∈ succ θ, ∃ β ∈ succ θ, α ∈ β ∧ Label θ i α ξ ∧
    Label θ i β η

instance LabelLT.definable : ℒₛₑₜ-relation₄[M] LabelLT := by unfold LabelLT; definability

lemma labelLT_wf {θ i f : M} (hθ : IsOrdinal θ) (hi : ∀ α ∈ θ, ∀ β ∈ θ, i ‘ α = i ‘ β → α = β)
    (hfs : ∀ n ∈ (ω : M), LabelLT θ i (f ‘ (succ n)) (f ‘ n)) : False := by
  obtain ⟨S, hS⟩ := separation_exists (succ θ) (fun β => ∃ n ∈ (ω : M), Label θ i β (f ‘ n))
      (by clear * -; definability)
  obtain ⟨-, -, β₀, hβ₀, -, -, hI₀⟩ := hfs 0 zero_mem_ω
  obtain ⟨β, hβ, hmin⟩ := exists_least_value (S := S) (fun β => β) (by definability)
    (fun β hβ => .of_mem (h := hθ.succ) ((hS β).1 hβ).1) ⟨β₀, (hS _).2 ⟨hβ₀, 0, zero_mem_ω, hI₀⟩⟩
  obtain ⟨-, n, hn, hIn⟩ := (hS β).1 hβ
  obtain ⟨α, hα, β', -, hαβ, hIα, hIβ⟩ := hfs n hn
  obtain rfl := hIβ.injective hi hIn
  exact hmin α ((hS α).2 ⟨hα, _, ω_succ_closed hn, hIα⟩) hαβ

/-- The rank of a node is at least its label. -/
lemma label_le_rank {lam θ i Rel rk D : M} (h0 : (0 : M) ∈ lam) (hs : ∀ α ∈ lam, succ α ∈ lam)
    (hrk : IsRankFunction ((ω : M) ^ (ω : M)) Rel rk) (hθ : IsOrdinal θ) (hi : ∀ α ∈ θ, i ‘ α ∈ lam)
    (hD₁ : ∀ ξ ∈ lam, ∃ x ∈ (ω : M) ^ (ω : M), ⟨ξ, x⟩ₖ ∈ D)
    (hD₂ : ∀ ξ ∈ lam, ∀ η ∈ lam, LabelLT θ i ξ η → ∀ x ∈ (ω : M) ^ (ω : M), ∀ y ∈ (ω : M) ^ (ω : M),
      ⟨ξ, x⟩ₖ ∈ D → ⟨η, y⟩ₖ ∈ D → ⟨x, y⟩ₖ ∈ Rel) :
    ∀ β ∈ succ θ, ∀ ξ ∈ lam, Label θ i β ξ → ∀ y ∈ (ω : M) ^ (ω : M), ⟨ξ, y⟩ₖ ∈ D → β ⊆ rk ‘ y := by
  by_contra! hcon
  obtain ⟨β₀, hβ₀, h₀⟩ := hcon
  obtain ⟨S, hS⟩ := separation_exists (succ θ)
      (fun β => ∃ ξ ∈ lam, Label θ i β ξ ∧ ∃ y ∈ (ω : M) ^ (ω : M), ⟨ξ, y⟩ₖ ∈ D ∧
    ¬ β ⊆ rk ‘ y) (by clear * -; definability)
  obtain ⟨β, hβ, hmin⟩ := exists_least_value (S := S) (fun β => β) (by definability)
    (fun β hβ => .of_mem (h := hθ.succ) ((hS β).1 hβ).1) ⟨β₀, (hS _).2 ⟨hβ₀, h₀⟩⟩
  obtain ⟨hβθ, ξ, hξ, hIβ, y, hy, hyD, hn⟩ := (hS β).1 hβ
  refine hn fun α hα => ?_
  have hαθ : α ∈ succ θ := hθ.succ.transitive _ hβθ _ hα
  obtain ⟨η, hη, hIα⟩ := Label.total h0 hs hi hαθ
  obtain ⟨x, hx, hxD⟩ := hD₁ η hη
  have hxy := hD₂ η hη ξ hξ ⟨α, hαθ, β, hβθ, hα, hIα, hIβ⟩ x hx y hy hxD hyD
  have h₁ := hrk.lt hy hx hxy
  have h₂ : α ⊆ rk ‘ x := by
    by_contra h'; exact hmin α ((hS α).2 ⟨hαθ, η, hη, hIα, x, hx, hxD, h'⟩) hα
  have h₃ := (hrk.2.2 y hy).1
  have h₄ := (hrk.2.2 x hx).1
  have h₅ : IsOrdinal α := .of_mem (h := hθ.succ) hαθ
  rcases IsOrdinal.subset_iff.1 h₂ with h' | h'
  · rw [h']; exact h₁
  · exact h₃.transitive _ h₁ _ h'

/-- **Second case of the game, abstract form.** Suppose that every relation on `lam` without
infinite descending sequences can be mapped into `Rel`. Then the set of ranks of `Rel` cannot be
injected into `lam`. -/
theorem no_small_rank {lam Rel rk : M} (h0 : (0 : M) ∈ lam) (hs : ∀ α ∈ lam, succ α ∈ lam)
    (hrk : IsRankFunction ((ω : M) ^ (ω : M)) Rel rk)
    (hinj : ∃ i : M, ∀ α ∈ range rk, i ‘ α ∈ lam ∧ ∀ β ∈ range rk, i ‘ α = i ‘ β → α = β)
    (hmap : ∀ A ⊆ lam ×ˢ lam, (¬ ∃ f ∈ lam ^ (ω : M), ∀ n ∈ (ω : M), ⟨f ‘ (succ n), f ‘ n⟩ₖ ∈ A) →
      ∃ D : M, (∀ ξ ∈ lam, ∃ x ∈ (ω : M) ^ (ω : M), ⟨ξ, x⟩ₖ ∈ D) ∧ ∀ ξ ∈ lam, ∀ η ∈ lam,
          ⟨ξ, η⟩ₖ ∈ A →
        ∀ x ∈ (ω : M) ^ (ω : M), ∀ y ∈ (ω : M) ^ (ω : M), ⟨ξ, x⟩ₖ ∈ D → ⟨η, y⟩ₖ ∈ D →
            ⟨x, y⟩ₖ ∈ Rel) : False := by
  obtain ⟨i, hi⟩ := hinj
  have hθ := isOrdinal_range_rank hrk
  have hf : rk ∈ range rk ^ ((ω : M) ^ (ω : M)) := hrk.2.1 ▸ hrk.1.mem_function
  have hi₁ : ∀ α ∈ range rk, i ‘ α ∈ lam := fun α hα => (hi α hα).1
  have hi₂ : ∀ α ∈ range rk, ∀ β ∈ range rk, i ‘ α = i ‘ β → α = β := fun α hα => (hi α hα).2
  obtain ⟨A, hA⟩ := separation_exists (lam ×ˢ lam)
      (fun z => LabelLT (range rk) i (kpair.π₁ z) (kpair.π₂ z))
    (by clear * -; definability)
  have hA' : ∀ ξ η, ⟨ξ, η⟩ₖ ∈ A ↔ (ξ ∈ lam ∧ η ∈ lam) ∧ LabelLT (range rk) i ξ η := fun ξ η => by
    rw [hA]; simp only [kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  obtain ⟨D, hD₁, hD₂⟩ := hmap A (fun z hz => ((hA z).1 hz).1) (by
    rintro ⟨f, hf, hfs⟩
    exact labelLT_wf hθ hi₂ fun n hn => ((hA' _ _).1 (hfs n hn)).2)
  have key := label_le_rank h0 hs hrk hθ hi₁ hD₁ fun ξ hξ η hη h =>
      hD₂ ξ hξ η hη ((hA' _ _).2 ⟨⟨hξ, hη⟩, h⟩)
  obtain ⟨ξ, hξ, hIθ⟩ := Label.total h0 hs hi₁ (mem_succ_self (range rk))
  obtain ⟨y, hy, hyD⟩ := hD₁ ξ hξ
  exact mem_irrefl _ (key _ (mem_succ_self _) ξ hξ hIθ y hy hyD _ (value_mem hf hy))

end ADPlus
