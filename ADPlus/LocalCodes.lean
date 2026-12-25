import ADPlus.LengthBound
import ADPlus.Pruning
import ADPlus.WadgeRank

/-!
# Local `∞`-Borel codes, and part (4) of the localization lemma

Let `M` satisfy ZF + `AD`, and let `K` be a transitive class that satisfies ZF and contains all
reals of `M`, for example `L(D, ℝ)`. If a set of reals in `K` is `∞`-Borel in `M`, then it is
`∞`-Borel in `K` (`Inner.isInfBorel`). This is a version of Larson, *Extensions of the Axiom of
Determinacy*, Corollary
8.18. No form of dependent choice is used.

*Proof.* In `K` take `θ` for the set `E` as in `exists_bound`, and apply `small_dichotomy` in `M` to
a code of `E`. By part (3) of the lemma the small code obtained belongs to `K`
(`subset_mem_of_small`, `isCodedFam_of_small`). In the first case it is a code for `E`. In the
second case `K` forms from the sequence of sets a prewellordering `W` of length `θ`, which is not
reducible to `E`. By Wadge's lemma in `K`, the complement of `E` is reducible to `W`, so `E` is the
preimage of the complement of `W` under a continuous function, and a code for it is obtained from
the code of the sequence.

Part (4) of the manuscript's Lemma `loc` also needs that every set of reals of `M` is `∞`-Borel. By
a theorem of Woodin this holds in all models of ZF + `AD` + Uniformization. In that generality it is
not proved in this project; it is stated as the named hypothesis `InfBorelExistence`, which occurs
only in theorems with `conditional` in their names. The main theorem does not use it: under `AD_ℝ`
the statement is proved (`ADReal.isInfBorel`), and `ADReal.loc_four` is part (4) without a
hypothesis.
-/

universe u

namespace ADPlus

section

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M]

namespace Inner

variable {K : Set M} [hK : IsTransClass K]
variable [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Nonempty (Inner K)] [(Inner K)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Transfer of small codes to `K` -/

/-- If `X ∈ K` is wellorderable and a real image in `K`, then `K` contains every subset of
`X` in `M`. -/
theorem subset_mem_of_small (hM : M ⊨ ZF) (hAD : AD M) (hreal : ∀ x ∈ (ω : M) ^ (ω : M), x ∈ K)
    {X : Inner K} (hwo : WO X) (hri : IsRealImage X) {S : M} (hS : S ⊆ X.val) : S ∈ K := by
  obtain ⟨γ, f, hγ, hf, hfi, hfs⟩ := hwo.orderType
  obtain ⟨g, hg, hgd, hgr⟩ := hri
  have hg' : ∃ g' : Inner K, ∀ β ∈ γ, ∃ x ∈ (ω : Inner K) ^ (ω : Inner K), g' ‘ x = β := by
    obtain ⟨G, hG⟩ := separation_exists (((ω : Inner K) ^ (ω : Inner K) : Inner K) ×ˢ γ)
      (fun p => ∃ x y, y ∈ X ∧ p = ⟨x, f ‘ y⟩ₖ ∧ ⟨x, y⟩ₖ ∈ g) (by clear * -; definability)
    refine ⟨G, fun β hβ => ?_⟩
    obtain ⟨y, hy, rfl⟩ := hfs β hβ
    obtain ⟨x, hx⟩ := mem_range_iff.1 (hgr y hy)
    have hxR := hgd x (mem_domain_of_kpair_mem hx)
    refine ⟨x, hxR, value_eq_of_unique ((hG _).2 ⟨kpair_mem_iff.2 ⟨hxR, hβ⟩, x, y, hy, rfl, hx⟩)
      fun ξ hξ => ?_⟩
    obtain ⟨-, x', y', -, h, h'⟩ := (hG _).1 hξ
    obtain ⟨rfl, rfl⟩ := kpair_iff.1 h
    rw [IsFunction.unique hx h']
  obtain ⟨U, hU⟩ := exists_param hM hAD hreal hγ hg'
  -- the image of `S` in `γ`
  obtain ⟨A, hA⟩ := separation_exists γ.val (fun β => ∃ x ∈ S, β = f.val ‘ x)
    (by clear * -; definability)
  obtain ⟨r, hr, hrA⟩ := hU A fun β hβ => ((hA β).1 hβ).1
  obtain ⟨S', hS'⟩ := separation_exists X (fun x => ⟨(⟨r, hreal r hr⟩ : Inner K), f ‘ x⟩ₖ ∈ U)
    (by clear * -; definability)
  have : S'.val = S := by
    refine val_eq_of (fun x => ?_) fun x hx => X.mem_of_mem_val (hS x hx)
    have hfx : ∀ x ∈ X, (f ‘ x).val ∈ γ.val := fun x hx => mem_iff.1 (value_mem hf hx)
    rw [hS', kpair_mem_iff', val_value']
    constructor
    · rintro ⟨hx, h⟩
      have hx' := hfx x hx
      rw [val_value'] at hx'
      obtain ⟨-, y, hy, hxy⟩ := (hA _).1 ((hrA _ hx').1 h)
      obtain ⟨y, rfl⟩ := exists_val (X.mem_of_mem_val (hS y hy))
      rw [← val_value', ← val_value', val_inj] at hxy
      rwa [hfi x hx y (mem_iff.2 (hS _ hy)) hxy]
    · intro hx
      have hxX : x ∈ X := mem_iff.2 (hS _ hx)
      have hx' := hfx x hxX
      rw [val_value'] at hx'
      exact ⟨hxX, (hrA _ hx').2 ((hA _).2 ⟨hx', _, hx, rfl⟩)⟩
  exact this ▸ S'.property

/-- The code `⟨Q', C', N', L', ν'⟩` of `K` is the image under `j` of the part `Q₀` of the code
`⟨C, N, L, ν⟩` of `M`. -/
structure IsImageCode (Y : Inner K) (C N L Q₀ ν j : M) (Q' C' N' L' ν' : Inner K) : Prop where
  nodes : ∀ ξ : Inner K, ξ ∈ Q' ↔ ∃ s ∈ Q₀, ξ.val = (j ‘ s)
  child : ∀ η ξ : Inner K, ∀ t ∈ Q₀, ∀ s ∈ Q₀, η.val = (j ‘ t) → ξ.val = (j ‘ s) →
      (⟨η, ξ⟩ₖ ∈ C' ↔ ⟨t, s⟩ₖ ∈ C)
  child_mem : C' ⊆ Q' ×ˢ Q'
  neg : ∀ ξ : Inner K, ∀ s ∈ Q₀, ξ.val = (j ‘ s) → (ξ ∈ N' ↔ s ∈ N)
  leaf : ∀ ξ p : Inner K, ∀ s ∈ Q₀, ξ.val = (j ‘ s) → (⟨ξ, p⟩ₖ ∈ L' ↔ ⟨s, p.val⟩ₖ ∈ L)
  leaf_mem : L' ⊆ Q' ×ˢ ((ω : Inner K) ×ˢ (ω : Inner K))
  root : ∀ y ∈ Y, (ν' ‘ y).val = (j ‘ (ν ‘ y.val))

set_option maxHeartbeats 1000000 in
-- Seven sets are formed in one proof, each with its own definability check.
theorem exists_imageCode (hM : M ⊨ ZF) (hAD : AD M) (hreal : ∀ x ∈ (ω : M) ^ (ω : M), x ∈ K)
    {X Y : Inner K} (hX : WO X) (hXr : IsRealImage X) (hY : WO Y) (hYr : IsRealImage Y)
    {Q C N L Q₀ ν j : M} (hG : IsRelCode Q C L)
    (hj : ∀ s ∈ Q₀, j ‘ s ∈ X.val ∧ ∀ t ∈ Q₀, j ‘ s = j ‘ t → s = t)
    (hν : ∀ y ∈ Y.val, ν ‘ y ∈ Q₀) :
    ∃ Q' C' N' L' ν' : Inner K, Q' ⊆ X ∧ IsImageCode Y C N L Q₀ ν j Q' C' N' L' ν' := by
  have hω : WO (ω : Inner K) := .ordinal IsOrdinal.ω
  have hωr : IsRealImage (ω : Inner K) := isRealImage_omega
  -- the images of the components of the code
  obtain ⟨Q₁, hQ₁⟩ := separation_exists X.val (fun ξ => ∃ s ∈ Q₀, ξ = j ‘ s)
    (by clear * -; definability)
  obtain ⟨C₁, hC₁⟩ := separation_exists (X ×ˢ X).val
    (fun p => ∃ t ∈ Q₀, ∃ s ∈ Q₀, p = ⟨j ‘ t, j ‘ s⟩ₖ ∧ ⟨t, s⟩ₖ ∈ C) (by clear * -; definability)
  obtain ⟨N₁, hN₁⟩ := separation_exists X.val (fun ξ => ∃ s ∈ Q₀, ξ = j ‘ s ∧ s ∈ N)
    (by clear * -; definability)
  obtain ⟨L₁, hL₁⟩ := separation_exists (X ×ˢ ((ω : Inner K) ×ˢ (ω : Inner K))).val
    (fun p => ∃ s ∈ Q₀, ∃ q, p = ⟨j ‘ s, q⟩ₖ ∧ ⟨s, q⟩ₖ ∈ L) (by clear * -; definability)
  obtain ⟨ν₁, hν₁⟩ := separation_exists (Y ×ˢ X).val (fun p => ∃ y, p = ⟨y, j ‘ (ν ‘ y)⟩ₖ)
    (by clear * -; definability)
  -- they belong to `K`
  obtain ⟨Q', rfl⟩ := exists_val (subset_mem_of_small hM hAD hreal hX hXr
    fun p hp => ((hQ₁ p).1 hp).1)
  obtain ⟨C', rfl⟩ := exists_val (subset_mem_of_small hM hAD hreal (hX.prod hX) (hXr.prod hXr)
    fun p hp => ((hC₁ p).1 hp).1)
  obtain ⟨N', rfl⟩ := exists_val (subset_mem_of_small hM hAD hreal hX hXr
    fun p hp => ((hN₁ p).1 hp).1)
  obtain ⟨L', rfl⟩ := exists_val (subset_mem_of_small hM hAD hreal (hX.prod (hω.prod hω))
    (hXr.prod (hωr.prod hωr)) fun p hp => ((hL₁ p).1 hp).1)
  obtain ⟨ν', rfl⟩ := exists_val (subset_mem_of_small hM hAD hreal (hY.prod hX) (hYr.prod hXr)
    fun p hp => ((hν₁ p).1 hp).1)
  have hQ' : ∀ ξ : Inner K, ξ ∈ Q' ↔ ∃ s ∈ Q₀, ξ.val = j ‘ s := fun ξ => by
    rw [mem_iff, hQ₁]
    exact ⟨fun h => h.2, fun ⟨s, hs, e⟩ => ⟨e ▸ (hj s hs).1, s, hs, e⟩⟩
  refine ⟨Q', C', N', L', ν', fun ξ hξ => mem_iff.2 ((hQ₁ _).1 (mem_iff.1 hξ)).1, hQ',
    fun η ξ t ht s hs e e' => ?_, fun p hp => ?_, fun ξ s hs e => ?_, fun ξ p s hs e => ?_,
    fun p hp => ?_, fun y hy => ?_⟩
  · rw [kpair_mem_iff', hC₁, val_prod, e, e', kpair_mem_iff]
    refine ⟨?_, fun h => ⟨⟨(hj t ht).1, (hj s hs).1⟩, t, ht, s, hs, rfl, h⟩⟩
    rintro ⟨-, t', ht', s', hs', h, h'⟩
    obtain ⟨h₁, h₂⟩ := kpair_iff.1 h
    rwa [(hj t ht).2 t' ht' h₁, (hj s hs).2 s' hs' h₂]
  · obtain ⟨hp', t, ht, s, hs, h₁, -⟩ := (hC₁ _).1 (mem_iff.1 hp)
    obtain ⟨η, -, ξ, -, rfl⟩ := mem_prod_iff.1 (mem_iff.2 hp' : p ∈ X ×ˢ X)
    rw [val_kpair] at h₁
    obtain ⟨h₁, h₃⟩ := kpair_iff.1 h₁
    exact kpair_mem_iff.2 ⟨(hQ' _).2 ⟨t, ht, h₁⟩, (hQ' _).2 ⟨s, hs, h₃⟩⟩
  · rw [mem_iff, hN₁, e]
    refine ⟨?_, fun h => ⟨(hj s hs).1, s, hs, rfl, h⟩⟩
    rintro ⟨-, s', hs', h, h'⟩
    rwa [(hj s hs).2 s' hs' h]
  · rw [kpair_mem_iff', hL₁, val_prod, e, kpair_mem_iff]
    refine ⟨?_, fun h => ⟨⟨(hj s hs).1, ?_⟩, s, hs, p.val, rfl, h⟩⟩
    · rintro ⟨-, s', hs', q, h, h'⟩
      obtain ⟨h₁, h₂⟩ := kpair_iff.1 h
      rwa [(hj s hs).2 s' hs' h₁, h₂]
    · simpa using (kpair_mem_iff.1 (hG.leaf _ h)).2
  · obtain ⟨hp', s, hs, q, h₁, -⟩ := (hL₁ _).1 (mem_iff.1 hp)
    obtain ⟨ξ, -, q', hq', rfl⟩ := mem_prod_iff.1 (mem_iff.2 hp' :
      p ∈ X ×ˢ ((ω : Inner K) ×ˢ (ω : Inner K)))
    rw [val_kpair] at h₁
    exact kpair_mem_iff.2 ⟨(hQ' _).2 ⟨s, hs, (kpair_iff.1 h₁).1⟩, hq'⟩
  · have hy' := mem_iff.1 hy
    rw [val_value']
    refine value_eq_of_unique ((hν₁ _).2 ⟨?_, y.val, rfl⟩) fun ξ hξ => ?_
    · rw [val_prod, kpair_mem_iff]; exact ⟨hy', (hj _ (hν _ hy')).1⟩
    · obtain ⟨-, y', h'⟩ := (hν₁ _).1 hξ
      obtain ⟨rfl, h'⟩ := kpair_iff.1 h'
      exact h'

/-- **Transfer to `K`.** Let `⟨Q, C, N, L⟩` be a relational code in `M`, and let `Q₀ ⊆ Q` be closed
under children. If `Q₀` can be mapped injectively into a small set of `K`, then a family coded by
nodes in `Q₀` is coded in `K`. -/
theorem isCodedFam_of_small (hM : M ⊨ ZF) (hAD : AD M) (hreal : ∀ x ∈ (ω : M) ^ (ω : M), x ∈ K)
    {X Y : Inner K} (hX : WO X) (hXr : IsRealImage X) (hY : WO Y) (hYr : IsRealImage Y)
    {Q C N L Q₀ ν j : M} (hG : IsRelCode Q C L) (hQ₀ : Q₀ ⊆ Q)
    (hcl : ∀ s ∈ Q₀, ∀ t, ⟨t, s⟩ₖ ∈ C → t ∈ Q₀)
    (hj : ∀ s ∈ Q₀, j ‘ s ∈ X.val ∧ ∀ t ∈ Q₀, j ‘ s = j ‘ t → s = t)
    (hν : ∀ y ∈ Y.val, ν ‘ y ∈ Q₀) {A : M → M → Prop}
    (h : ∀ x ∈ (ω : M) ^ (ω : M), ∃ E, IsRelTruth Q C N L x E ∧ ∀ y ∈ Y.val, ν ‘ y ∈ E ↔ A y x) :
    IsCodedFam Y (fun y x => A y.val x.val) := by
  obtain ⟨Q', C', N', L', ν', hQX, hI⟩ :=
    exists_imageCode (N := N) hM hAD hreal hX hXr hY hYr hG hj hν
  have hiQ : ∀ s ∈ Q₀, ∃ ξ ∈ Q', ξ.val = j ‘ s := fun s hs => by
    obtain ⟨ξ, h'⟩ := exists_val (X.mem_of_mem_val (hj s hs).1)
    exact ⟨ξ, (hI.nodes _).2 ⟨s, hs, h'⟩, h'⟩
  refine ⟨Q', C', N', L', ν', hX.mono hQX, ⟨hI.child_mem, fun S hS hne => ?_, hI.leaf_mem⟩,
    fun y hy => (hI.nodes _).2 ⟨_, hν _ (mem_iff.1 hy), hI.root y hy⟩, fun x hx => ?_⟩
  · obtain ⟨S', hS'⟩ := separation_exists Q₀ (fun s => j ‘ s ∈ S.val) (by clear * -; definability)
    have hex : ∃ s, s ∈ S' := by
      obtain ⟨ξ, hξ⟩ := hne
      obtain ⟨s, hs, e⟩ := (hI.nodes ξ).1 (hS ξ hξ)
      exact ⟨s, (hS' s).2 ⟨hs, e ▸ mem_iff.1 hξ⟩⟩
    obtain ⟨z, hz, hmin⟩ := hG.wf S' (fun s hs => hQ₀ s ((hS' s).1 hs).1) hex
    obtain ⟨hzQ, hzS⟩ := (hS' z).1 hz
    obtain ⟨ζ, -, e⟩ := hiQ z hzQ
    refine ⟨ζ, mem_iff.2 (e ▸ hzS), fun η hη h' => ?_⟩
    obtain ⟨t, ht, e'⟩ := (hI.nodes η).1 (hS η hη)
    exact hmin t ((hS' t).2 ⟨ht, e' ▸ mem_iff.1 hη⟩) ((hI.child η ζ t ht z hzQ e' e).1 h')
  · -- truth sets
    obtain ⟨E, ⟨hEQ, hE⟩, hEA⟩ := h x.val (val_reals hreal ▸ mem_iff.1 hx)
    obtain ⟨E₁, hE₁⟩ := separation_exists X.val (fun ξ => ∃ s ∈ Q₀, ξ = j ‘ s ∧ s ∈ E)
      (by clear * -; definability)
    obtain ⟨E', rfl⟩ := exists_val (subset_mem_of_small hM hAD hreal hX hXr
      fun p hp => ((hE₁ p).1 hp).1)
    have hEi : ∀ ξ : Inner K, ∀ s ∈ Q₀, ξ.val = j ‘ s → (ξ ∈ E' ↔ s ∈ E) := fun ξ s hs e => by
      rw [mem_iff, hE₁, e]
      refine ⟨?_, fun h => ⟨(hj s hs).1, s, hs, rfl, h⟩⟩
      rintro ⟨-, s', hs', h, h'⟩
      rwa [(hj s hs).2 s' hs' h]
    have hE'Q : ∀ ξ ∈ E', ξ ∈ Q' := fun ξ hξ => by
      obtain ⟨-, s, hs, e, -⟩ := (hE₁ _).1 (mem_iff.1 hξ)
      exact (hI.nodes _).2 ⟨s, hs, e⟩
    have hR : ∀ ξ : Inner K, ∀ s ∈ Q₀, ξ.val = j ‘ s → (Reach C' L' x E' ξ ↔ Reach C L x.val E s) :=
      fun ξ s hs e => by
        refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
        · rintro ⟨η, hη, h'⟩
          obtain ⟨t, ht, e'⟩ := (hI.nodes η).1 (hE'Q η hη)
          exact ⟨t, (hEi η t ht e').1 hη, (hI.child η ξ t ht s hs e' e).1 h'⟩
        · rintro ⟨t, ht, h'⟩
          have htQ := hcl s hs t h'
          obtain ⟨η, -, e'⟩ := hiQ t htQ
          exact ⟨η, (hEi η t htQ e').2 ht, (hI.child η ξ t htQ s hs e' e).2 h'⟩
        · rintro ⟨p, hp, h'⟩
          exact ⟨p.val, mem_iff.1 hp, (hI.leaf ξ p s hs e).1 h'⟩
        · rintro ⟨p, hp, h'⟩
          obtain ⟨p, rfl⟩ := exists_val (x.mem_of_mem_val hp)
          exact ⟨p, mem_iff.2 hp, (hI.leaf ξ p s hs e).2 h'⟩
    refine ⟨E', ⟨hE'Q, fun ξ hξ => ?_⟩, fun y hy => ?_⟩
    · obtain ⟨s, hs, e⟩ := (hI.nodes ξ).1 hξ
      rw [hI.neg ξ s hs e, hEi ξ s hs e, hR ξ s hs e]
      exact hE s (hQ₀ s hs)
    · have hy' := mem_iff.1 hy
      rw [hEi _ _ (hν _ hy') (hI.root y hy)]
      exact hEA _ hy'

/-! ### The main argument -/

/-- `K` has the same finite sequences of elements of a small set as `M`. -/
lemma val_finSeq_of_small (hM : M ⊨ ZF) (hAD : AD M) (hreal : ∀ x ∈ (ω : M) ^ (ω : M), x ∈ K)
    {X : Inner K} (hwo : WO X) (hri : IsRealImage X) : (finSeq X).val = finSeq X.val := by
  have hω : WO (ω : Inner K) := .ordinal IsOrdinal.ω
  refine val_eq_of (fun s => ?_) fun s hs => ?_
  · rw [mem_finSeq_iff, mem_finSeq_iff]
    constructor
    · rintro ⟨n, hn, hs⟩; exact ⟨n.val, mem_ω_iff.1 hn, mem_function_iff'.1 hs⟩
    · rintro ⟨n, hn, hs⟩
      obtain ⟨n, rfl⟩ := exists_val (mem_of_mem_val (ω : Inner K) (by simpa using hn))
      exact ⟨n, mem_ω_iff.2 hn, mem_function_iff'.2 hs⟩
  · obtain ⟨n, hn, hs⟩ := mem_finSeq_iff.1 hs
    refine subset_mem_of_small hM hAD hreal (hω.prod hwo) (isRealImage_omega.prod hri)
      fun p hp => ?_
    rw [val_prod, val_ω]
    exact prod_subset_prod_of_subset (subset_omega_of_mem n hn) (subset_refl _) p
      (subset_prod_of_mem_function hs p hp)

lemma isCodedFam_of_isSmallFam (hM : M ⊨ ZF) (hAD : AD M) (hreal : ∀ x ∈ (ω : M) ^ (ω : M), x ∈ K)
    {θ Y : Inner K} (hθ : IsOrdinal θ) (hθr : IsRealImage θ) (hY : WO Y) (hYr : IsRealImage Y)
    {A : M → M → Prop} (h : IsSmallFam θ.val Y.val A) :
    IsCodedFam Y (fun y x => A y.val x.val) := by
  obtain ⟨Q, C, N, L, Q₀, ν, j, hG, hQ₀, hcl, hj, hν, h⟩ := h
  have hθw : WO θ := .ordinal hθ
  refine isCodedFam_of_small hM hAD hreal hθw.finSeq hθr.finSeq hY hYr (j := j) hG hQ₀ hcl ?_ hν h
  rwa [val_finSeq_of_small hM hAD hreal hθw hθr]

/-- **Local codes**, for the Foundation library. -/
theorem isInfBorel_of_val (hM : M ⊨ ZF) (hKZF : Inner K ⊨ ZF) (hAD : AD M) (hADK : AD (Inner K))
    (hreal : ∀ x ∈ (ω : M) ^ (ω : M), x ∈ K) {E : Inner K}
    (hE : IsInfBorel ((ω : M) ^ (ω : M)) E.val) : IsInfBorel ((ω : Inner K) ^ (ω : Inner K)) E := by
  have hRv := val_reals hreal
  have hER : E ⊆ (ω : Inner K) ^ (ω : Inner K) := fun x hx => by
    obtain ⟨c, -, h⟩ := hE
    exact mem_iff.2 (hRv ▸ ((h x.val).1 (mem_iff.1 hx)).1)
  obtain ⟨j, hj⟩ := exists_coding_seq (M := Inner K)
  obtain ⟨θ, hθ, h0, hθr, hbound⟩ := exists_bound hj E
  have h1v : ({∅} : Inner K).val = {∅} := by simp
  have h1w : WO ({∅} : Inner K) := (WO.ordinal (IsOrdinal.ω (V := Inner K))).mono fun x hx => by
    obtain rfl := mem_singleton_iff.1 hx; exact empty_mem_ω
  rcases small_dichotomy hM (θ := θ.val) (isOrdinal_val_iff.2 hθ)
      (by simpa using mem_iff.1 h0) hE with
    h | ⟨A, h, hirr⟩
  · rw [← h1v] at h
    refine IsCodedFam.isInfBorel hKZF hER ((isCodedFam_of_isSmallFam hM hAD hreal hθ hθr h1w
      (isRealImage_singleton _) h).congr fun y _ x _ => mem_iff.symm)
  · have hcod := isCodedFam_of_isSmallFam hM hAD hreal hθ hθr (.ordinal hθ) hθr h
    obtain ⟨A', hA'⟩ := hcod.exists_set
    have hθt : ∀ α ∈ θ, ∀ β ∈ α, β ∈ θ := fun α hα β hβ => hθ.transitive _ hα _ hβ
    obtain ⟨W, hW⟩ := separation_exists ((ω : Inner K) ^ (ω : Inner K)) (InW j A' θ)
      (by unfold InW; clear * -; definability)
    have hnle : ¬ WLE W E := by
      refine hbound A' W (fun α hα => ?_) hW
      obtain ⟨x, hx, hxA, hxn⟩ := hirr α.val (mem_iff.1 hα)
      obtain ⟨x, rfl⟩ := exists_val (hreal x hx)
      have hx' : x ∈ (ω : Inner K) ^ (ω : Inner K) := mem_iff.2 (hRv ▸ hx)
      exact ⟨x, hx', (hA' α hα x hx').2 hxA, fun β hβ h => hxn β.val (mem_iff.1 hβ)
        ((hA' β (hθt α hα β hβ) x hx').1 h)⟩
    -- Wadge's lemma in `K`
    have hle := ((hADK.wadge hKZF E (fun z hz => ((hW z).1 hz).1)).resolve_left hnle).compl
    obtain ⟨f, hf, hc, hEf⟩ := wadgeLE_iff.1 hle
    refine IsCodedFam.isInfBorel hKZF hER (((hcod.compl_pairs hj hθ).preimage hf hc).congr
      fun _ _ x hx => ?_)
    have hfx := value_mem hf hx
    have h₁ : x ∈ E ↔ f ‘ x ∉ W := by
      have := hEf x
      simp only [mem_sdiff_iff, hx, hfx, true_and, not_not] at this
      exact this
    rw [h₁, hW, and_iff_right hfx]
    refine not_congr (exists_congr fun α => and_congr_right fun hα => ?_)
    have h₀ := nth_mem hj hfx zero_mem_ω
    have h₁ := nth_mem hj hfx one_mem_ω
    rw [hA' α hα _ h₀]
    exact and_congr_right fun _ => forall₂_congr fun β hβ =>
      not_congr (hA' β (hθt α hα β hβ) _ h₁).symm

end Inner

/-! ### Part (4) of the localization lemma -/

/-- **Local `∞`-Borel codes.** Let `M` satisfy ZF + `AD`, and let `K` be a transitive class that
satisfies ZF and contains all reals of `M`. If a set of reals in `K` is `∞`-Borel in `M`, then it is
`∞`-Borel in `K`. -/
theorem Inner.isInfBorel {K : Set M} [IsTransClass K] (hM : M ⊨ ZF) (hKZF : Inner K ⊨ ZF)
    (hreal : ∀ x R : M, IsReals R → x ε R → x ∈ K) (hAD : AD M) {R E : Inner K} (hR : IsReals R)
    (hE : IsInfBorel R.val E.val) : IsInfBorel R E := by
  have : Nonempty M := ⟨R.val⟩
  have := ToFoundation.models_ZF hM
  have : Nonempty (Inner K) := ⟨R⟩
  have := ToFoundation.models_ZF hKZF
  have hreal' : ∀ x ∈ (ω : M) ^ (ω : M), x ∈ K := fun x hx => hreal x _ (isReals_iff.2 rfl) hx
  obtain rfl := isReals_iff.1 hR
  rw [Inner.val_reals hreal'] at hE
  exact Inner.isInfBorel_of_val hM hKZF hAD (hAD.inner hM hKZF hreal) hreal' hE

/-- The case of `L(D, ℝ)`. -/
theorem LReal.isInfBorel (hM : M ⊨ ZF) (hAD : AD M) {D R : M} (hR : IsReals R) {R' E : LReal D R}
    (hR' : IsReals R') (hE : IsInfBorel R E.val) : IsInfBorel R' E := by
  have : Nonempty M := ⟨D⟩
  have := ToFoundation.models_ZF hM
  have : IsTransClass {x : M | InLReal D R x} := ⟨InLReal.of_mem⟩
  have hN := LReal.models_ZF hM D R
  have hreal : ∀ x R'' : M, IsReals R'' → x ε R'' → x ∈ {x : M | InLReal D R x} :=
      fun x R'' hR'' hx => by
    obtain rfl := isReals_iff.1 hR
    obtain rfl := isReals_iff.1 hR''
    exact (inLReal_right D _).of_mem hx
  have hRR : R'.val = R := by
    have : Nonempty (LReal D R) := ⟨R'⟩
    have := ToFoundation.models_ZF hN
    obtain rfl := isReals_iff.1 hR
    obtain rfl := isReals_iff.1 hR'
    exact Inner.val_reals (K := {x : M | InLReal D ((ω : M) ^ (ω : M)) x}) fun x hx =>
      hreal x _ (isReals_iff.2 rfl) hx
  exact Inner.isInfBorel (K := {x : M | InLReal D R x}) hM hN hreal hAD hR' (by rwa [hRR])

/-- The set of reals of `L(D, ℝ)` is that of `M`. -/
lemma LReal.val_isReals (hM : M ⊨ ZF) {D R : M} (hR : IsReals R) {R' : LReal D R}
    (hR' : IsReals R') : R'.val = R := by
  have : Nonempty M := ⟨D⟩
  have := ToFoundation.models_ZF hM
  have : IsTransClass {x : M | InLReal D R x} := ⟨InLReal.of_mem⟩
  have : Nonempty (LReal D R) := ⟨R'⟩
  have := ToFoundation.models_ZF (LReal.models_ZF hM D R)
  obtain rfl := isReals_iff.1 hR
  obtain rfl := isReals_iff.1 hR'
  exact Inner.val_reals (K := {x : M | InLReal D ((ω : M) ^ (ω : M)) x}) fun x hx =>
    (inLReal_right D _).of_mem hx

end

/-- **Named hypothesis** (Woodin): in every model of ZF + `AD` + Uniformization, every set of reals
is `∞`-Borel. See Larson, *Extensions of the Axiom of Determinacy*, Theorem 11.19. The passage from
the definition used there to wellfounded trees is Theorem 8.7, (2)⟹(1), with Remark 8.9. -/
def InfBorelExistence : Prop :=
  ∀ (M : Type u) [setLang.Structure M], M ⊨ ZF → AD M → Uniformization M →
    ∀ R A : M, IsReals R → Sub A R → IsInfBorel R A

/-- **Lemma `loc`(4) of the manuscript, conditional on `InfBorelExistence`.** -/
theorem ADReal.loc_four_conditional (hBorel : InfBorelExistence.{u}) {M : Type u}
    [setLang.Structure M] (hM : M ⊨ ZF) (h : ADReal M) {D R : M} (hR : IsReals R)
    {R' E : LReal D R} (hR' : IsReals R') (hE : Sub E R') : IsInfBorel R' E := by
  have : Nonempty M := ⟨D⟩
  have := ToFoundation.models_ZF hM
  refine LReal.isInfBorel hM (h.ad hM) hR hR'
    (hBorel M hM (h.ad hM) (h.uniformization hM) R E.val hR fun x hx => ?_)
  have hx' : (⟨x, InLReal.of_mem E.property hx⟩ : LReal D R) ε R' := hE _ (Inner.rel_iff.2 hx)
  exact LReal.val_isReals hM hR hR' ▸ Inner.rel_iff.1 hx'

end ADPlus
