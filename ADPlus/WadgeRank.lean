import ADPlus.MartinMonk
import ADPlus.Rank
import ADPlus.CodingLemma
import ADPlus.Sentences

/-!
# Wadge ranks, and part (2) of the localization lemma

Let `M` satisfy ZF + `AD` + `DC_ℝ`. The Wadge order is wellfounded, so that every set of reals has a
Wadge rank (`AD.exists_wadgeRank`), and only one (`IsWadgeRank.unique`). Let `K` be a transitive
class that satisfies ZF and contains all reals of `M`, for example `L(D, ℝ)`.

* (2a) The rank of a set of reals in `K` is the same in `K` and in `M` (`Inner.isWadgeRank_iff`). No
  determinacy or choice is assumed of `K`.
* (2c) If `B` has at most the rank of a set in `K`, then `B` belongs to `K`
  (`Inner.mem_of_wadgeRank_le`).
* (2b) If `B` and `D` have the same rank, then `L(B, ℝ) = L(D, ℝ)` (`inLReal_iff_of_wadgeRank_eq`).
  Hence one formula without parameters defines `L(D, ℝ)` from the rank of `D`
  (`realize_fInLOfRank`).
-/

universe u

namespace ADPlus

section

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M]

/-! ### Wadge rank -/

/-- `ρ` assigns to every subset `C` of `R` an ordinal, the least one greater than the ordinals
assigned to the sets strictly below `C` in the Wadge order. -/
def IsWadgeRankFunction (R ρ : M) : Prop :=
  (∃ P Y, (∀ x, x ε P ↔ Sub x R) ∧ IsFunc ρ P Y) ∧
    ∀ C α, App ρ C α → IsOrd α ∧ ∀ ξ, ξ ε α ↔
      ∃ C' β, WadgeLE R C' C ∧ ¬ WadgeLE R C C' ∧ App ρ C' β ∧ (ξ ε β ∨ ξ = β)

/-- The set `B` of reals has Wadge rank `α`. -/
def IsWadgeRank (R B α : M) : Prop := ∃ ρ, IsWadgeRankFunction R ρ ∧ App ρ B α

section rank

variable [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

lemma wlt_definable : ℒₛₑₜ-relation[M] WLT := by
  have := wle_definable (M := M)
  unfold WLT
  definability

/-- The strict Wadge order on the sets of reals, as a set. -/
lemma exists_wadgeRel : ∃ E : M, ∀ A B, ⟨A, B⟩ₖ ∈ E ↔
    (A ⊆ (ω : M) ^ (ω : M) ∧ B ⊆ (ω : M) ^ (ω : M)) ∧ WLT A B := by
  have hd := wlt_definable (M := M)
  obtain ⟨E, hE⟩ := separation_exists (℘ ((ω : M) ^ (ω : M)) ×ˢ ℘ ((ω : M) ^ (ω : M)))
    (fun p => WLT (kpair.π₁ p) (kpair.π₂ p)) (by definability)
  exact ⟨E, fun A B => by rw [hE, kpair_mem_iff, mem_power_iff, mem_power_iff]; simp⟩

lemma isWadgeRankFunction_iff {E ρ : M} (hE : ∀ A B, ⟨A, B⟩ₖ ∈ E ↔
    (A ⊆ (ω : M) ^ (ω : M) ∧ B ⊆ (ω : M) ^ (ω : M)) ∧ WLT A B) :
    IsWadgeRankFunction ((ω : M) ^ (ω : M)) ρ ↔ IsRankFunction (℘ ((ω : M) ^ (ω : M))) E ρ := by
  have hP : ∀ P : M, (∀ x, x ε P ↔ Sub x ((ω : M) ^ (ω : M))) ↔ P = ℘ ((ω : M) ^ (ω : M)) :=
    fun P => by
      rw [mem_ext_iff]
      exact forall_congr' fun x => iff_congr Iff.rfl mem_power_iff.symm
  constructor
  · rintro ⟨⟨P, Y, hPR, hρ⟩, h⟩
    obtain rfl := (hP P).1 hPR
    have hρ' := isFunc_iff.1 hρ
    refine ⟨IsFunction.of_mem hρ', domain_eq_of_mem_function hρ', fun B hB => ?_⟩
    obtain ⟨ho, h⟩ := h B _ (app_iff.2 (kpair_value_mem hρ' hB))
    refine ⟨isOrd_iff.1 ho, fun ξ => (h ξ).trans ⟨?_, ?_⟩⟩
    · rintro ⟨C, β, h₁, h₂, h₃, h₄⟩
      have h₃' := app_iff.1 h₃
      have hC := (mem_of_mem_functions hρ' h₃').1
      refine ⟨C, hC, (hE _ _).2 ⟨⟨mem_power_iff.1 hC, mem_power_iff.1 hB⟩, h₁, h₂⟩, ?_⟩
      rw [value_eq hρ' h₃']
      exact mem_succ_iff.2 h₄.symm
    · rintro ⟨C, hC, hCB, hξ⟩
      obtain ⟨-, h₁, h₂⟩ := (hE _ _).1 hCB
      exact ⟨C, _, h₁, h₂, app_iff.2 (kpair_value_mem hρ' hC), (mem_succ_iff.1 hξ).symm⟩
  · rintro ⟨hf, hdom, h⟩
    have hρ' : ρ ∈ range ρ ^ ℘ ((ω : M) ^ (ω : M)) := hdom ▸ hf.mem_function
    refine ⟨⟨_, _, (hP _).2 rfl, isFunc_iff.2 hρ'⟩, fun B α hBα => ?_⟩
    have hBα' := app_iff.1 hBα
    have hB := (mem_of_mem_functions hρ' hBα').1
    obtain rfl := value_eq hρ' hBα'
    obtain ⟨ho, h⟩ := h B hB
    refine ⟨isOrd_iff.2 ho, fun ξ => (h ξ).trans ⟨?_, ?_⟩⟩
    · rintro ⟨C, hC, hCB, hξ⟩
      obtain ⟨-, h₁, h₂⟩ := (hE _ _).1 hCB
      exact ⟨C, _, h₁, h₂, app_iff.2 (kpair_value_mem hρ' hC), (mem_succ_iff.1 hξ).symm⟩
    · rintro ⟨C, β, h₁, h₂, h₃, h₄⟩
      have h₃' := app_iff.1 h₃
      have hC := (mem_of_mem_functions hρ' h₃').1
      refine ⟨C, hC, (hE _ _).2 ⟨⟨mem_power_iff.1 hC, mem_power_iff.1 hB⟩, h₁, h₂⟩, ?_⟩
      rw [value_eq hρ' h₃']
      exact mem_succ_iff.2 h₄.symm

lemma wadgeRel_wf (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) {E : M} (hE : ∀ A B, ⟨A, B⟩ₖ ∈ E ↔
    (A ⊆ (ω : M) ^ (ω : M) ∧ B ⊆ (ω : M) ^ (ω : M)) ∧ WLT A B) :
    WellFoundedOn (℘ ((ω : M) ^ (ω : M))) E := fun S hS hne => by
  obtain ⟨B, hB, h⟩ := hAD.wadge_wellfounded hM hDC (fun B hB => mem_power_iff.1 (hS B hB)) hne
  exact ⟨B, hB, fun C hC hCB => h C hC ((hE _ _).1 hCB).2⟩

end rank

/-- **Wadge ranks exist** in every model of ZF + `AD` + `DC_ℝ`. -/
theorem AD.exists_wadgeRank (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) {R : M} (hR : IsReals R) :
    ∃ ρ, IsWadgeRankFunction R ρ := by
  have : Nonempty M := ⟨R⟩
  have := ToFoundation.models_ZF hM
  obtain rfl := isReals_iff.1 hR
  obtain ⟨E, hE⟩ := exists_wadgeRel (M := M)
  obtain ⟨ρ, hρ⟩ := exists_rank (wadgeRel_wf hM hAD hDC hE)
  exact ⟨ρ, (isWadgeRankFunction_iff hE).2 hρ⟩

/-- The Wadge rank of a set of reals is unique. -/
theorem IsWadgeRank.unique (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) {R : M} (hR : IsReals R)
    {B α β : M} (h : IsWadgeRank R B α) (h' : IsWadgeRank R B β) : α = β := by
  have : Nonempty M := ⟨R⟩
  have := ToFoundation.models_ZF hM
  obtain rfl := isReals_iff.1 hR
  obtain ⟨E, hE⟩ := exists_wadgeRel (M := M)
  obtain ⟨ρ, hρ, hα⟩ := h
  obtain ⟨ρ', hρ', hβ⟩ := h'
  have h₁ := (isWadgeRankFunction_iff hE).1 hρ
  have h₂ := (isWadgeRankFunction_iff hE).1 hρ'
  have hf : ρ ∈ range ρ ^ ℘ ((ω : M) ^ (ω : M)) := h₁.2.1 ▸ h₁.1.mem_function
  have hf' : ρ' ∈ range ρ' ^ ℘ ((ω : M) ^ (ω : M)) := h₂.2.1 ▸ h₂.1.mem_function
  have hB := (mem_of_mem_functions hf (app_iff.1 hα)).1
  rw [← value_eq hf (app_iff.1 hα), ← value_eq hf' (app_iff.1 hβ)]
  exact h₁.eq (wadgeRel_wf hM hAD hDC hE) h₂ (subset_refl _) (fun _ _ _ => Iff.rfl) B hB

/-! ### Absoluteness of the Wadge rank -/

namespace Inner

variable {K : Set M} [hK : IsTransClass K]
variable [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Nonempty (Inner K)] [(Inner K)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

lemma wle_val_iff (hreal : ∀ x ∈ (ω : M) ^ (ω : M), x ∈ K) {A B : Inner K} :
    WLE A.val B.val ↔ WLE A B := by
  rw [wle_iff hreal]
  exact ⟨fun ⟨A', h, h'⟩ => val_inj.1 h ▸ h', fun h => ⟨A, rfl, h⟩⟩

lemma isRankFunction_val {X E ρ : Inner K} (h : IsRankFunction X E ρ) :
    IsRankFunction X.val E.val ρ.val := by
  obtain ⟨hf, hdom, h⟩ := h
  have hρ : ρ ∈ range ρ ^ X := hdom ▸ hf.mem_function
  refine ⟨IsFunction.of_mem (mem_function_iff'.1 hρ), by rw [← val_domain, hdom], fun x hx => ?_⟩
  obtain ⟨x, rfl⟩ := exists_val (X.mem_of_mem_val hx)
  obtain ⟨ho, h⟩ := h x (mem_iff.2 hx)
  rw [← val_value']
  refine ⟨isOrdinal_val_iff.2 ho, fun ξ => ⟨fun hξ => ?_, ?_⟩⟩
  · obtain ⟨ξ, rfl⟩ := exists_val (mem_of_mem_val _ hξ)
    obtain ⟨y, hy, hyx, hξ⟩ := (h ξ).1 (mem_iff.2 hξ)
    exact ⟨y.val, mem_iff.1 hy, kpair_mem_iff'.1 hyx, by simpa using mem_iff.1 hξ⟩
  · rintro ⟨y, hy, hyx, hξ⟩
    obtain ⟨y, rfl⟩ := exists_val (X.mem_of_mem_val hy)
    rw [← val_value', ← val_succ] at hξ
    obtain ⟨ξ, rfl⟩ := exists_val (mem_of_mem_val _ hξ)
    exact mem_iff.1 ((h ξ).2 ⟨y, mem_iff.2 hy, kpair_mem_iff'.2 hyx, mem_iff.2 hξ⟩)

/-- The Wadge order of `K`, as a set of `M`, is wellfounded. -/
lemma wadgeRel_val_wf (hM : M ⊨ ZF) (hreal : ∀ x ∈ (ω : M) ^ (ω : M), x ∈ K) (hAD : AD M)
    (hDC : DCReal M) {E' : Inner K} (hE' : ∀ A B : Inner K, ⟨A, B⟩ₖ ∈ E' ↔
      (A ⊆ (ω : Inner K) ^ (ω : Inner K) ∧ B ⊆ (ω : Inner K) ^ (ω : Inner K)) ∧ WLT A B) :
    WellFoundedOn (℘ ((ω : Inner K) ^ (ω : Inner K))).val E'.val := by
  obtain ⟨E, hE⟩ := exists_wadgeRel (M := M)
  have hwf := wadgeRel_wf hM hAD hDC hE
  have hsub : ∀ B : Inner K, B ⊆ (ω : Inner K) ^ (ω : Inner K) ↔ B.val ⊆ (ω : M) ^ (ω : M) :=
    fun B => by rw [subset_iff, val_reals hreal]
  intro S hS hne
  have hS' : ∀ x ∈ S, x ∈ ℘ ((ω : M) ^ (ω : M)) := fun x hx => by
    obtain ⟨x, rfl⟩ := exists_val (mem_of_mem_val _ (hS x hx))
    exact mem_power_iff.2 ((hsub x).1 (mem_power_iff.1 (mem_iff.2 (hS _ hx))))
  obtain ⟨z, hz, h⟩ := hwf S hS' hne
  refine ⟨z, hz, fun y hy hyz => h y hy ?_⟩
  obtain ⟨z, rfl⟩ := exists_val (mem_of_mem_val _ (hS z hz))
  obtain ⟨y, rfl⟩ := exists_val (mem_of_mem_val _ (hS y hy))
  obtain ⟨⟨h₁, h₂⟩, hlt⟩ := (hE' _ _).1 (kpair_mem_iff'.2 hyz)
  rw [hE, ← hsub, ← hsub]
  exact ⟨⟨h₁, h₂⟩, (wle_val_iff hreal).2 hlt.1, fun h => hlt.2 ((wle_val_iff hreal).1 h)⟩

/-- The rank function of `K` is the restriction of the one of `M`. -/
lemma exists_wadgeRank_val (hM : M ⊨ ZF) (hreal : ∀ x ∈ (ω : M) ^ (ω : M), x ∈ K) (hAD : AD M)
    (hDC : DCReal M) : ∃ ρ : Inner K, IsWadgeRankFunction ((ω : Inner K) ^ (ω : Inner K)) ρ ∧
      ∀ ρ' : M, IsWadgeRankFunction ((ω : M) ^ (ω : M)) ρ' → ∀ B : Inner K,
        B ⊆ (ω : Inner K) ^ (ω : Inner K) → (ρ ‘ B).val = ρ' ‘ B.val := by
  obtain ⟨E, hE⟩ := exists_wadgeRel (M := M)
  obtain ⟨E', hE'⟩ := exists_wadgeRel (M := Inner K)
  have hRv := val_reals hreal
  have hwf := wadgeRel_wf hM hAD hDC hE
  have hsub : ∀ B : Inner K, B ⊆ (ω : Inner K) ^ (ω : Inner K) ↔ B.val ⊆ (ω : M) ^ (ω : M) :=
    fun B => by rw [subset_iff, hRv]
  have hEE : ∀ A B : Inner K, ⟨A, B⟩ₖ ∈ E' ↔ ⟨A.val, B.val⟩ₖ ∈ E := fun A B => by
    rw [hE, hE', hsub, hsub, WLT, WLT, wle_val_iff hreal, wle_val_iff hreal]
  -- `K` inherits wellfoundedness
  have hwf' : WellFoundedOn (℘ ((ω : Inner K) ^ (ω : Inner K))) E' := fun S hS ⟨B, hB⟩ => by
    obtain ⟨z, hz, h⟩ := hwf S.val (fun x hx => by
      obtain ⟨x, rfl⟩ := exists_val (S.mem_of_mem_val hx)
      exact mem_power_iff.2 ((hsub x).1 (mem_power_iff.1 (hS x (mem_iff.2 hx))))) ⟨B.val, mem_iff.1 hB⟩
    obtain ⟨z, rfl⟩ := exists_val (S.mem_of_mem_val hz)
    exact ⟨z, mem_iff.2 hz, fun y hy hyz => h y.val (mem_iff.1 hy) ((hEE _ _).1 hyz)⟩
  obtain ⟨ρ, hρ⟩ := exists_rank hwf'
  refine ⟨ρ, (isWadgeRankFunction_iff hE').2 hρ, fun ρ' hρ' B hB => ?_⟩
  have hX : (℘ ((ω : Inner K) ^ (ω : Inner K))).val ⊆ ℘ ((ω : M) ^ (ω : M)) := fun x hx => by
    obtain ⟨x, rfl⟩ := exists_val (mem_of_mem_val _ hx)
    exact mem_power_iff.2 ((hsub x).1 (mem_power_iff.1 (mem_iff.2 hx)))
  rw [val_value']
  refine (isRankFunction_val hρ).eq ?_ ((isWadgeRankFunction_iff hE).1 hρ') hX (fun x hx y => ?_)
    B.val (mem_iff.1 (mem_power_iff.2 hB))
  · intro S hS hne
    obtain ⟨z, hz, h⟩ := hwf S (fun x hx => hX x (hS x hx)) hne
    refine ⟨z, hz, fun y hy hyz => h y hy ?_⟩
    obtain ⟨z, rfl⟩ := exists_val (mem_of_mem_val _ (hS z hz))
    obtain ⟨y, rfl⟩ := exists_val (mem_of_mem_val _ (hS y hy))
    exact (hEE _ _).1 (kpair_mem_iff'.2 hyz)
  · obtain ⟨x, rfl⟩ := exists_val (mem_of_mem_val _ hx)
    constructor
    · rintro ⟨hy, hyx⟩
      obtain ⟨-, hlt⟩ := (hE _ _).1 hyx
      obtain ⟨y, rfl, -⟩ := (wle_iff hreal).1 hlt.1
      exact ⟨mem_iff.1 (mem_power_iff.2 ((hsub y).2 (mem_power_iff.1 hy))),
        kpair_mem_iff'.1 ((hEE _ _).2 hyx)⟩
    · rintro ⟨hy, hyx⟩
      obtain ⟨y, rfl⟩ := exists_val (mem_of_mem_val _ hy)
      exact ⟨hX _ hy, (hEE _ _).1 (kpair_mem_iff'.2 hyx)⟩

end Inner

/-! ### Part (2) of the localization lemma -/

section main

variable {K : Set M} [hK : IsTransClass K]

/-- **Part (2a): Wadge ranks are absolute.** Let `M` satisfy ZF + `AD` + `DC_ℝ`, and let `K` be a
transitive class that satisfies ZF and contains all reals of `M`. Then `K` has a Wadge rank
function, and the rank of a set of reals in `K` is the same in `K` and in `M`. -/
theorem Inner.isWadgeRank_iff (hM : M ⊨ ZF) (hKZF : Inner K ⊨ ZF)
    (hreal : ∀ x R : M, IsReals R → x ε R → x ∈ K) (hAD : AD M) (hDC : DCReal M) {R : Inner K}
    (hR : IsReals R) : (∃ ρ, IsWadgeRankFunction R ρ) ∧ ∀ B α : Inner K,
      IsWadgeRank R B α ↔ IsWadgeRank R.val B.val α.val := by
  have : Nonempty M := ⟨R.val⟩
  have := ToFoundation.models_ZF hM
  have : Nonempty (Inner K) := ⟨R⟩
  have := ToFoundation.models_ZF hKZF
  have hreal' : ∀ x ∈ (ω : M) ^ (ω : M), x ∈ K := fun x hx => hreal x _ (isReals_iff.2 rfl) hx
  obtain rfl := isReals_iff.1 hR
  have hRv := Inner.val_reals hreal'
  obtain ⟨ρ, hρ, hval⟩ := Inner.exists_wadgeRank_val hM hreal' hAD hDC
  obtain ⟨ρ', hρ'⟩ := hAD.exists_wadgeRank hM hDC (isReals_iff.2 rfl : IsReals ((ω : M) ^ (ω : M)))
  refine ⟨⟨ρ, hρ⟩, fun B α => ?_⟩
  rw [hRv]
  obtain ⟨E, hE⟩ := exists_wadgeRel (M := M)
  obtain ⟨E', hE'⟩ := exists_wadgeRel (M := Inner K)
  -- the rank of `B` is the value of the rank function
  have h₁ : ∀ σ : Inner K, IsWadgeRankFunction ((ω : Inner K) ^ (ω : Inner K)) σ →
      (App σ B α ↔ B ⊆ (ω : Inner K) ^ (ω : Inner K) ∧ (σ ‘ B).val = α.val) := fun σ hσ => by
    have h := (isWadgeRankFunction_iff hE').1 hσ
    have hf : σ ∈ range σ ^ ℘ ((ω : Inner K) ^ (ω : Inner K)) := h.2.1 ▸ h.1.mem_function
    rw [app_iff, Inner.val_inj]
    constructor
    · intro h'; exact ⟨mem_power_iff.1 (mem_of_mem_functions hf h').1, value_eq hf h'⟩
    · rintro ⟨h', rfl⟩; exact kpair_value_mem hf (mem_power_iff.2 h')
  have h₂ : ∀ σ : M, IsWadgeRankFunction ((ω : M) ^ (ω : M)) σ →
      (App σ B.val α.val ↔ B.val ⊆ (ω : M) ^ (ω : M) ∧ σ ‘ B.val = α.val) := fun σ hσ => by
    have h := (isWadgeRankFunction_iff hE).1 hσ
    have hf : σ ∈ range σ ^ ℘ ((ω : M) ^ (ω : M)) := h.2.1 ▸ h.1.mem_function
    rw [app_iff]
    constructor
    · intro h'; exact ⟨mem_power_iff.1 (mem_of_mem_functions hf h').1, value_eq hf h'⟩
    · rintro ⟨h', h''⟩; exact h'' ▸ kpair_value_mem hf (mem_power_iff.2 h')
  have hs : B ⊆ (ω : Inner K) ^ (ω : Inner K) ↔ B.val ⊆ (ω : M) ^ (ω : M) := by
    rw [Inner.subset_iff, hRv]
  constructor
  · rintro ⟨σ, hσ, h⟩
    obtain ⟨hB, h⟩ := (h₁ σ hσ).1 h
    refine ⟨ρ', hρ', (h₂ ρ' hρ').2 ⟨hs.1 hB, ?_⟩⟩
    -- in `K` the rank function is unique
    have hu : (σ ‘ B).val = ρ' ‘ B.val := by
      have hX := (Inner.isRankFunction_val ((isWadgeRankFunction_iff hE').1 hσ))
      have hX' := (Inner.isRankFunction_val ((isWadgeRankFunction_iff hE').1 hρ))
      rw [← hval ρ' hρ' B hB, Inner.val_value', Inner.val_value']
      refine IsRankFunction.eq ?_ hX hX' (subset_refl _) (fun _ _ _ => Iff.rfl) _
        (Inner.mem_iff.1 (mem_power_iff.2 hB))
      exact Inner.wadgeRel_val_wf hM hreal' hAD hDC hE'
    rw [← hu, h]
  · rintro ⟨σ, hσ, h⟩
    obtain ⟨hB, h⟩ := (h₂ σ hσ).1 h
    exact ⟨ρ, hρ, (h₁ ρ hρ).2 ⟨hs.2 hB, by rw [hval σ hσ B (hs.2 hB), h]⟩⟩

/-- **Part (2c): initial segments.** If `C` is a set of reals in `K` and the Wadge rank of a set `B`
of reals of `M` is at most that of `C`, then `B` belongs to `K`. The manuscript proves and uses
this, but does not include it in the statement of its Lemma `loc`(2). -/
theorem Inner.mem_of_wadgeRank_le (hM : M ⊨ ZF) (hKZF : Inner K ⊨ ZF)
    (hreal : ∀ x R : M, IsReals R → x ε R → x ∈ K) (hAD : AD M) (hDC : DCReal M) {R B β γ : M}
    (hR : IsReals R) {C : Inner K} (hB : IsWadgeRank R B β) (hC : IsWadgeRank R C.val γ)
    (hle : β ε γ ∨ β = γ) : B ∈ K := by
  have : Nonempty M := ⟨R⟩
  have := ToFoundation.models_ZF hM
  have : Nonempty (Inner K) := ⟨C⟩
  have := ToFoundation.models_ZF hKZF
  have hreal' : ∀ x ∈ (ω : M) ^ (ω : M), x ∈ K := fun x hx => hreal x _ (isReals_iff.2 rfl) hx
  obtain rfl := isReals_iff.1 hR
  obtain ⟨E, hE⟩ := exists_wadgeRel (M := M)
  obtain ⟨ρ, hρ, hBβ⟩ := hB
  have hCγ : App ρ C.val γ := by
    obtain ⟨ρ', hρ', h⟩ := hC
    have h₁ := (isWadgeRankFunction_iff hE).1 hρ
    have h₂ := (isWadgeRankFunction_iff hE).1 hρ'
    have hf : ρ ∈ range ρ ^ ℘ ((ω : M) ^ (ω : M)) := h₁.2.1 ▸ h₁.1.mem_function
    have hf' : ρ' ∈ range ρ' ^ ℘ ((ω : M) ^ (ω : M)) := h₂.2.1 ▸ h₂.1.mem_function
    have hCP := (mem_of_mem_functions hf' (app_iff.1 h)).1
    rw [app_iff, ← value_eq hf' (app_iff.1 h),
      ← h₁.eq (wadgeRel_wf hM hAD hDC hE) h₂ (subset_refl _) (fun _ _ _ => Iff.rfl) _ hCP]
    exact kpair_value_mem hf hCP
  have h₁ := (isWadgeRankFunction_iff hE).1 hρ
  have hf : ρ ∈ range ρ ^ ℘ ((ω : M) ^ (ω : M)) := h₁.2.1 ▸ h₁.1.mem_function
  have hBP := (mem_of_mem_functions hf (app_iff.1 hBβ)).1
  have hCP := (mem_of_mem_functions hf (app_iff.1 hCγ)).1
  have hB' := mem_power_iff.1 hBP
  have hC' := mem_power_iff.1 hCP
  -- sets reducible to `C` are in `K`
  have hin : ∀ A : M, WLE A C.val → A ∈ K := fun A h => by
    obtain ⟨A', rfl, -⟩ := (Inner.wle_iff hreal').1 h; exact A'.property
  rcases hAD.wadge hM B hC' with h | h
  · by_cases h' : WLE B C.val
    · exact hin B h'
    · -- `C` is strictly below `B`, so its rank is smaller
      have hlt := h₁.lt hBP hCP ((hE _ _).2 ⟨⟨hC', hB'⟩, h, h'⟩)
      rw [value_eq hf (app_iff.1 hBβ), value_eq hf (app_iff.1 hCγ)] at hlt
      rcases hle with hle | rfl
      · exact absurd hlt (mem_asymm hle)
      · exact absurd hlt (mem_irrefl _)
  · have hc := hin _ h
    have hRK : ((ω : M) ^ (ω : M)) ∈ K := Inner.val_reals hreal' ▸ Inner.property _
    have hd := (((⟨_, hRK⟩ : Inner K) \ ⟨_, hc⟩ : Inner K)).property
    rw [Inner.val_sdiff] at hd
    convert hd using 1
    ext x
    simp only [mem_sdiff_iff]
    exact ⟨fun hx => ⟨hB' x hx, fun h => h.2 hx⟩, fun ⟨hx, h⟩ => by by_contra h'; exact h ⟨hx, h'⟩⟩

end main

/-- **Part (2b)**: if `B` and `D` are sets of reals with the same Wadge rank, then
`L(B, ℝ) = L(D, ℝ)`. -/
theorem inLReal_iff_of_wadgeRank_eq (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) {R B D α : M}
    (hR : IsReals R) (hB : IsWadgeRank R B α) (hD : IsWadgeRank R D α) (x : M) :
    InLReal B R x ↔ InLReal D R x := by
  suffices h : ∀ B D : M, IsWadgeRank R B α → IsWadgeRank R D α → InLReal B R x → InLReal D R x from
    ⟨h B D hB hD, h D B hD hB⟩
  intro B D hB hD hx
  have : Nonempty M := ⟨R⟩
  have := ToFoundation.models_ZF hM
  have : IsTransClass {x : M | InLReal D R x} := ⟨InLReal.of_mem⟩
  have hN := LReal.models_ZF hM D R
  refine InLReal.mem_of_transitive (K := {x : M | InLReal D R x}) hM hN
    (fun α hα => inLReal_ordinal D R hα) ?_ (inLReal_right D R) hx
  refine Inner.mem_of_wadgeRank_le (K := {x : M | InLReal D R x}) hM hN (fun x R' hR' hx => ?_) hAD
    hDC hR (C := ⟨D, inLReal_left D R⟩) hB hD (.inr rfl)
  obtain rfl := isReals_iff.1 hR
  obtain rfl := isReals_iff.1 hR'
  exact (inLReal_right D _).of_mem hx

/-- Hence `L(D, ℝ)` is determined by the Wadge rank of `D`. -/
theorem inLReal_iff_exists_wadgeRank (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) {R D α : M}
    (hR : IsReals R) (hD : IsWadgeRank R D α) (x : M) :
    InLReal D R x ↔ ∃ B, IsWadgeRank R B α ∧ InLReal B R x :=
  ⟨fun h => ⟨D, hD, h⟩, fun ⟨_, hB, h⟩ => (inLReal_iff_of_wadgeRank_eq hM hAD hDC hR hB hD x).1 h⟩

/-! ### The case of `L(D, ℝ)` under `AD_ℝ` -/

/-- **Lemma `loc`(2) of the manuscript**: if `M` satisfies ZF + `AD_ℝ` and `D` is a set of reals,
then the Wadge rank of a set of reals in `L(D, ℝ)` is absolute, every set of reals of at most the
rank of such a set is in `L(D, ℝ)`, and `L(B, ℝ) = L(D, ℝ)` if `B` has the same rank as `D`. -/
theorem ADReal.loc_two (hM : M ⊨ ZF) (h : ADReal M) {D R : M} (hR : IsReals R) :
    (∀ R' B α : LReal D R, IsReals R' → (IsWadgeRank R' B α ↔ IsWadgeRank R B.val α.val)) ∧
    (∀ (C : LReal D R) (B β γ : M), IsWadgeRank R B β → IsWadgeRank R C.val γ →
      (β ε γ ∨ β = γ) → InLReal D R B) ∧
    ∀ B α, IsWadgeRank R B α → IsWadgeRank R D α → ∀ x, InLReal B R x ↔ InLReal D R x := by
  have : Nonempty M := ⟨D⟩
  have := ToFoundation.models_ZF hM
  have : IsTransClass {x : M | InLReal D R x} := ⟨InLReal.of_mem⟩
  have hN := LReal.models_ZF hM D R
  have hAD := h.ad hM
  have hDC := h.dcReal hM
  have hreal : ∀ x R' : M, IsReals R' → x ε R' → x ∈ {x : M | InLReal D R x} := fun x R' hR' hx => by
    obtain rfl := isReals_iff.1 hR
    obtain rfl := isReals_iff.1 hR'
    exact (inLReal_right D _).of_mem hx
  refine ⟨fun R' B α hR' => ?_, fun C B β γ hB hC hle =>
    Inner.mem_of_wadgeRank_le (K := {x : M | InLReal D R x}) hM hN hreal hAD hDC hR hB hC hle,
    fun B α hB hD => inLReal_iff_of_wadgeRank_eq hM hAD hDC hR hB hD⟩
  have hRR : R'.val = R := by
    have : Nonempty (LReal D R) := ⟨R'⟩
    have := ToFoundation.models_ZF hN
    obtain rfl := isReals_iff.1 hR
    obtain rfl := isReals_iff.1 hR'
    exact Inner.val_reals (K := {x : M | InLReal D ((ω : M) ^ (ω : M)) x}) fun x hx =>
      hreal x _ (isReals_iff.2 rfl) hx
  have := (Inner.isWadgeRank_iff (K := {x : M | InLReal D R x}) hM hN hreal hAD hDC hR').2 B α
  rwa [hRR] at this

end

open scoped ADPlus.ToFoundation

/-! ### The formula defining `L(D, ℝ)` from the Wadge rank of `D` -/

section formula

open FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {M : Type u} [setLang.Structure M]

def level.dfn : SetTheorySemisentence 3 := “z B α. !levelBlueprint.result_dfn z α B”
def InL.dfn : SetTheorySemisentence 2 := “B x. ∃ α, !IsOrdinal.dfn α ∧ ∃ z, !level.dfn z B α ∧ x ∈ z”
def InLReal.dfn : SetTheorySemisentence 3 :=
  “D R x. ∃ P, !doubleton.dfn P D R ∧ ∃ B, !TransitiveClosure.transClosure.dfn B P ∧ !InL.dfn B x”

section
variable [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

instance level.defined : ℒₛₑₜ-function₂[M] level via level.dfn := ⟨fun v => by
  have h := (levelConstruction (M := M)).result_defined_iff ![v 0, v 2, v 1]
  have e : (Semiterm.val v Empty.elim ∘
      (![#0, #2, #1] : Fin 3 → SetTheorySemiterm Empty 3)) = ![v 0, v 2, v 1] := by
    funext i; match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  simp only [level.dfn, Semiformula.eval_substs, level]
  refine Iff.trans (iff_of_eq ?_) (h.trans (iff_of_eq ?_))
  · exact congrArg (fun w => levelBlueprint.result_dfn.Evalb w) e
  · exact congrArg (fun w => v 0 = levelConstruction.result w (v 2))
      (funext fun i => by match i with | 0 => rfl)⟩

instance InL.defined : ℒₛₑₜ-relation[M] InL via InL.dfn := ⟨fun v => by simp [InL.dfn, InL]⟩

lemma eval_inLReal (D R x : M) : InLReal.dfn.Evalb ![D, R, x] ↔ InLReal D R x := by
  simp [InLReal.dfn, inLReal_iff, pair_eq_doubleton]
end


end formula

section

open FirstOrder Language BoundedFormula

variable {M : Type u} [setLang.Structure M] {n : ℕ}

/-- `x ∈ L(D, ℝ)`, as a formula of our language. -/
def fInLReal (D R x : Fin n) : Fml n :=
  inst ![D, R, x] (ToFoundation.translateWith InLReal.dfn Empty.elim id)

lemma realize_fInLReal (hM : M ⊨ ZF) (D R x : Fin n) (v : Empty → M) (xs : Fin n → M) :
    (fInLReal D R x).Realize v xs ↔ InLReal (xs D) (xs R) (xs x) := by
  have : Nonempty M := ⟨xs D⟩
  have := ToFoundation.models_ZF hM
  rw [fInLReal, realize_inst, ToFoundation.realize_translateWith, ← eval_inLReal]
  refine iff_of_eq (congrArg₂ (fun w e => FFL.FirstOrder.Semiformula.Eval w e InLReal.dfn)
    (funext fun i => ?_) (funext fun a => a.elim))
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

/-- `A` is Wadge reducible to `B`. -/
def fWadgeLE (R A B : Fin n) : Fml n :=
  fEx fun f => fIsFunc f R⁺ R⁺ ⊓ (fIsCont f R⁺ ⊓ fAll fun x => fMem x A⁺⁺ ⇔
    (fMem x R⁺⁺ ⊓ fEx fun y => fApp f⁺⁺ x⁺ y ⊓ fMem y B⁺⁺⁺))

@[simp] lemma realize_fWadgeLE (R A B : Fin n) (v : Empty → M) (xs : Fin n → M) :
    (fWadgeLE R A B).Realize v xs ↔ WadgeLE (xs R) (xs A) (xs B) := by
  simp [fWadgeLE, WadgeLE]

/-- `ρ` is the Wadge rank function. -/
def fIsWadgeRankFunction (R ρ : Fin n) : Fml n :=
  (fEx fun P => fEx fun Y => (fAll fun x => fMem x P⁺⁺ ⇔ fSub x R⁺⁺⁺) ⊓ fIsFunc ρ⁺⁺ P⁺ Y) ⊓
  fAll fun C => fAll fun α => fApp ρ⁺⁺ C⁺ α ⟹ (fIsOrd α ⊓ fAll fun ξ => fMem ξ α⁺ ⇔
    fEx fun C' => fEx fun β => fWadgeLE R⁺⁺⁺⁺⁺ C'⁺ C⁺⁺⁺⁺ ⊓ (∼(fWadgeLE R⁺⁺⁺⁺⁺ C⁺⁺⁺⁺ C'⁺) ⊓
      (fApp ρ⁺⁺⁺⁺⁺ C'⁺ β ⊓ (fMem ξ⁺⁺ β ⊔ fEq ξ⁺⁺ β))))

@[simp] lemma realize_fIsWadgeRankFunction (R ρ : Fin n) (v : Empty → M) (xs : Fin n → M) :
    (fIsWadgeRankFunction R ρ).Realize v xs ↔ IsWadgeRankFunction (xs R) (xs ρ) := by
  simp [fIsWadgeRankFunction, IsWadgeRankFunction]

/-- `B` has Wadge rank `α`. -/
def fIsWadgeRank (R B α : Fin n) : Fml n :=
  fEx fun ρ => fIsWadgeRankFunction R⁺ ρ ⊓ fApp ρ B⁺ α⁺

@[simp] lemma realize_fIsWadgeRank (R B α : Fin n) (v : Empty → M) (xs : Fin n → M) :
    (fIsWadgeRank R B α).Realize v xs ↔ IsWadgeRank (xs R) (xs B) (xs α) := by
  simp [fIsWadgeRank, IsWadgeRank]

/-- The formula "some set of reals `B` has Wadge rank `α`, and `x ∈ L(B, ℝ)`" in the variables `x`,
`α`. -/
def fInLOfRank : Fml 2 :=
  fEx fun R => fEx fun B => fIsReals R⁺ ⊓ (fIsWadgeRank R⁺ B 1 ⊓ fInLReal B R⁺ 0)

/-- **Definability of `L(D, ℝ)` from an ordinal** (part (2) of the localization lemma). There is one
formula, without parameters, that defines `L(D, ℝ)` from the Wadge rank of `D`, in every model of
ZF + `AD` + `DC_ℝ` and for every set `D` of reals. -/
theorem realize_fInLOfRank (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) {R D α : M} (hR : IsReals R)
    (hD : IsWadgeRank R D α) (x : M) :
    fInLOfRank.Realize Empty.elim ![x, α] ↔ InLReal D R x := by
  rw [inLReal_iff_exists_wadgeRank hM hAD hDC hR hD x]
  simp only [fInLOfRank, realize_fEx, realize_inf, realize_fIsReals, realize_fIsWadgeRank,
    realize_fInLReal hM]
  constructor
  · rintro ⟨R', B, hR', h, h'⟩
    obtain rfl : R' = R := IsReals.eq hM hR' hR
    exact ⟨B, h, h'⟩
  · rintro ⟨B, h, h'⟩
    exact ⟨R, B, hR, h, h'⟩

end

end ADPlus
