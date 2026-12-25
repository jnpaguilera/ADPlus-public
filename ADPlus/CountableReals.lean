import ADPlus.CountableOrdinals

/-!
# Wellorderable sets of subsets of `ω` are countable

Under `AD + DC_ℝ` there is no injective function from the countable ordinals into the power set of
`ω` (`IsDegSys.not_injective`). *Proof.* Let `o(x)` be the supremum of the countable ordinals coded
by reals reducible to `x`. If `I` is injective, then for each `n` the statement `n ∈ I(o(x))` is
decided on a cone. So `I(o(x))`, and hence `o(x)`, is constant on a cone; but `o(x)` exceeds every
given countable ordinal on a cone.

It follows that every wellorderable set of subsets of `ω` is countable (`IsDegSys.countable_of_wo`).
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The supremum of the countable ordinals coded by reals reducible to `x`. -/
noncomputable def supRk (j F x : M) : M := ⋃ˢ (repl (fun e => rk j (rev F e x)) (by definability) ω)

lemma mem_supRk_iff {j F x β : M} : β ∈ supRk j F x ↔ ∃ e ∈ (ω : M), β ∈ rk j (rev F e x) := by
  simp only [supRk, mem_sUnion_iff, repl_spec]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, h⟩; exact ⟨e, he, h⟩
  · rintro ⟨e, he, h⟩; exact ⟨_, ⟨e, he, rfl⟩, h⟩

instance supRk_definable : ℒₛₑₜ-function₃[M] supRk := by
  have : ℒₛₑₜ-relation₄[M] (fun a j F x => ∀ β, β ∈ a ↔ ∃ e ∈ (ω : M), β ∈ rk j (rev F e x)) := by
    definability
  refine this.of_iff fun v => ?_
  simp only [mem_ext_iff (x := v 0), mem_supRk_iff]
  exact Iff.rfl

lemma supRk_ordinal (j F x : M) : IsOrdinal (supRk j F x) := by
  refine IsOrdinal.sUnion fun α hα => ?_
  obtain ⟨e, -, rfl⟩ := (repl_spec _).1 hα
  exact (rk_ctbl _ _).1

/-- The supremum of countably many coded ordinals is countable. No choice is needed. -/
lemma supRk_ctbl {j F x : M} (hj : IsCoding j) : IsCtblOrd (supRk j F x) := by
  refine ⟨supRk_ordinal j F x, ?_⟩
  obtain ⟨g, hg⟩ := separation_exists ((ω : M) ×ˢ supRk j F x)
      (fun p => ∃ e ∈ (ω : M), ∃ n ∈ (ω : M), ∃ ρ,
    kpair.π₁ p = (j ‘ e) ‘ n ∧ IsRankFunction ω (wrel j (rev F e x)) ρ ∧ kpair.π₂ p = ρ ‘ n) (by
      have h₁ : ℒₛₑₜ-relation₃[M] IsRankFunction := KDef.definable (K := (∅ : Set M)) inferInstance
      have h₂ : ℒₛₑₜ-function₂[M] wrel := KDef.definable (K := (∅ : Set M)) inferInstance
      clear * - h₁ h₂; definability)
  have hg' : ∀ k β, ⟨k, β⟩ₖ ∈ g ↔ (k ∈ (ω : M) ∧ β ∈ supRk j F x) ∧ ∃ e ∈ (ω : M), ∃ n ∈ (ω : M),
      ∃ ρ,
      k = (j ‘ e) ‘ n ∧ IsRankFunction ω (wrel j (rev F e x)) ρ ∧ β = ρ ‘ n := fun k β => by
    rw [hg]; simp only [kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  refine ⟨g, fun β hβ => ?_⟩
  obtain ⟨e, he, hβe⟩ := mem_supRk_iff.1 hβ
  by_cases h : ∃ ρ, IsRankFunction ω (wrel j (rev F e x)) ρ
  · obtain ⟨ρ, hρ⟩ := h
    rw [rk_eq hρ] at hβe
    obtain ⟨n, hn⟩ := mem_range_iff.1 hβe
    have hf : ρ ∈ range ρ ^ (ω : M) := hρ.2.1 ▸ hρ.1.mem_function
    have hnω := (mem_of_mem_functions hf hn).1
    have hk : (j ‘ e) ‘ n ∈ (ω : M) := value_mem (value_mem hj.1 he) hnω
    refine ⟨_, hk, value_eq_of_unique ((hg' _ _).2 ⟨⟨hk, hβ⟩, e, he, n, hnω, ρ, rfl, hρ,
      (value_eq hf hn).symm⟩) fun β' h' => ?_⟩
    obtain ⟨-, e', he', n', hn', ρ', hk', hρ', rfl⟩ := (hg' _ _).1 h'
    obtain ⟨rfl, rfl⟩ := hj.2 e he e' he' n hnω n' hn' hk'
    rw [← value_eq hf hn]
    exact (hρ.eq hρ.wf hρ' (subset_refl _) (fun _ _ _ => Iff.rfl) n hnω).symm
  · rw [rk_of_not h] at hβe; exact absurd hβe (by simp)

namespace IsDegSys

variable {j c F : M} (h : IsDegSys j c F)

include h

lemma supRk_invariant {x y : M} (hx : x ∈ (ω : M) ^ (ω : M)) (hy : y ∈ (ω : M) ^ (ω : M))
    (hxy : RLe F x y) (hyx : RLe F y x) : supRk j F x = supRk j F y := by
  have key : ∀ {x y : M}, y ∈ (ω : M) ^ (ω : M) → RLe F x y → supRk j F x ⊆ supRk j F y :=
    fun {x y} hy hxy β hβ => by
      obtain ⟨e, he, hβ⟩ := mem_supRk_iff.1 hβ
      obtain ⟨d, hd, h'⟩ := h.trans hy ⟨e, he, rfl⟩ hxy
      exact mem_supRk_iff.2 ⟨d, hd, by rwa [h']⟩
  exact subset_antisymm (key hy hxy) (key hx hyx)

/-- **There is no sequence of distinct subsets of `ω` indexed by the countable ordinals.** -/
theorem not_injective (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) (I : M → M)
    (hI : ℒₛₑₜ-function₁ I)
    (hsub : ∀ γ, IsCtblOrd γ → I γ ⊆ (ω : M))
    (hinj : ∀ γ δ, IsCtblOrd γ → IsCtblOrd δ → I γ = I δ → γ = δ) : False := by
  -- each statement `n ∈ I(o(x))` is decided on a cone
  have hdec : ∀ n ∈ (ω : M), OnCone F fun x => ∀ y ∈ (ω : M) ^ (ω : M), RLe F x y →
      (n ∈ I (supRk j F x) ↔ n ∈ I (supRk j F y)) := fun n _ => by
    rcases h.cone_or hM hAD (fun x => n ∈ I (supRk j F x)) (by clear * - hI; definability)
      (fun x hx y hy hxy hyx h' => by rwa [← h.supRk_invariant hx hy hxy hyx]) with ⟨r, hr, h'⟩
          | ⟨r, hr, h'⟩
    · exact ⟨r, hr, fun x hx hrx y hy hxy =>
        iff_of_true (h' x hx hrx) (h' y hy (h.trans hy hrx hxy))⟩
    · exact ⟨r, hr, fun x hx hrx y hy hxy =>
        iff_of_false (h' x hx hrx) (h' y hy (h.trans hy hrx hxy))⟩
  obtain ⟨r, hr, h'⟩ := h.cone_forall hDC _ (by clear * - hI; definability) hdec
  -- a code of the successor of `o(r)`
  have hr0 := supRk_ctbl (F := F) (x := r) h.coding
  have hs : IsCtblOrd (succ (supRk j F r)) := by
    obtain ⟨ho, g, hg⟩ := hr0
    obtain ⟨g', hg'⟩ := separation_exists ((ω : M) ×ˢ succ (supRk j F r)) (fun p =>
      (kpair.π₁ p = 0 ∧ kpair.π₂ p = supRk j F r) ∨ ∃ n, kpair.π₁ p = succ n ∧ kpair.π₂ p = g ‘ n)
      (by clear * -; definability)
    have hv : ∀ k β, ⟨k, β⟩ₖ ∈ g' ↔ (k ∈ (ω : M) ∧ β ∈ succ (supRk j F r)) ∧
        ((k = 0 ∧ β = supRk j F r) ∨ ∃ n, k = succ n ∧ β = g ‘ n) := fun k β => by
      rw [hg']; simp only [kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
    refine ⟨ho.succ, g', fun β hβ => ?_⟩
    rcases mem_succ_iff.1 hβ with rfl | hβ'
    · refine ⟨0, zero_mem_ω, value_eq_of_unique ((hv _ _).2 ⟨⟨zero_mem_ω, hβ⟩, .inl ⟨rfl, rfl⟩⟩) ?_⟩
      intro β' h'
      rcases ((hv _ _).1 h').2 with ⟨-, h'⟩ | ⟨n, h', -⟩
      · exact h'
      · exact absurd h'.symm (succ_ne_zero n)
    · obtain ⟨n, hn, rfl⟩ := hg β hβ'
      refine ⟨succ n, ω_succ_closed hn, value_eq_of_unique
        ((hv _ _).2 ⟨⟨ω_succ_closed hn, hβ⟩, .inr ⟨n, rfl, rfl⟩⟩) fun β' h' => ?_⟩
      rcases ((hv _ _).1 h').2 with ⟨h', -⟩ | ⟨m, h₂, h₃⟩
      · exact absurd h' (succ_ne_zero n)
      · rw [h₃, succ_inj.1 h₂]
  obtain ⟨w, hw, hwr⟩ := exists_rk h.coding hs
  have hz := rpair_mem h.coding hr hw
  have hle := h.le_rpair hr hw
  -- `o` is constant above `r`, but larger at a real computing `w`
  have heq : supRk j F r = supRk j F (rpair j r w) := by
    refine hinj _ _ hr0 (supRk_ctbl h.coding) ?_
    ext n
    by_cases hn : n ∈ (ω : M)
    · exact h' r hr (h.refl hr) n hn _ hz hle.1
    · exact iff_of_false (fun h => hn (hsub _ hr0 n h)) fun h' =>
        hn (hsub _ (supRk_ctbl h.coding) n h')
  obtain ⟨e, he, hew⟩ := hle.2
  have : supRk j F r ∈ supRk j F (rpair j r w) :=
    mem_supRk_iff.2 ⟨e, he, by rw [hew, hwr]; exact mem_succ_self _⟩
  rw [← heq] at this
  exact mem_irrefl _ this

/-- **Wellorderable sets of subsets of `ω` are countable** under `AD + DC_ℝ`. -/
theorem countable_of_wo (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) {X : M}
    (hX : ∀ a ∈ X, a ⊆ (ω : M))
    (hwo : WO X) : ∃ γ f : M, IsCtblOrd γ ∧ f ∈ γ ^ X ∧ (∀ a ∈ X, ∀ b ∈ X, f ‘ a = f ‘ b → a = b) ∧
      ∀ ξ ∈ γ, ∃ a ∈ X, f ‘ a = ξ := by
  obtain ⟨γ, f, hγ, hf, hinj, hs⟩ := hwo.orderType
  refine ⟨γ, f, ?_, hf, hinj, hs⟩
  by_contra hcon
  -- all countable ordinals are below `γ`
  have hall : ∀ δ, IsCtblOrd δ → δ ∈ γ := fun δ hδ => by
    have := hδ.1
    rcases IsOrdinal.mem_trichotomy (α := δ) (β := γ) with h' | rfl | h'
    · exact h'
    · exact absurd hδ hcon
    · obtain ⟨g, hg⟩ := hδ.2
      exact absurd ⟨hγ, g, fun β hβ => hg β (hδ.1.transitive _ h' _ hβ)⟩ hcon
  let I : M → M := fun δ => the fun a => a ∈ X ∧ f ‘ a = δ
  have hId : ℒₛₑₜ-function₁ I := by
    have : KFun (Set.univ : Set M) (fun v : Fin 1 → M => the fun a => a ∈ X ∧ f ‘ a = v 0) := by
      have hX : KElem (Set.univ : Set M) X := KElem.of_mem trivial
      have hf : KElem (Set.univ : Set M) f := KElem.of_mem trivial
      exact KFun.the (P := fun v a => a ∈ X ∧ f ‘ a = v 0) (by clear * - hX hf; kdefinability)
    exact KDef.definable this
  have hIv : ∀ δ, IsCtblOrd δ → I δ ∈ X ∧ f ‘ (I δ) = δ := fun δ hδ => by
    obtain ⟨a, ha, h'⟩ := hs δ (hall δ hδ)
    have : I δ = a := the_eq ⟨ha, h'⟩ fun b hb => hinj b hb.1 a ha (hb.2.trans h'.symm)
    rw [this]; exact ⟨ha, h'⟩
  exact h.not_injective hM hAD hDC I hId (fun δ hδ => hX _ (hIv δ hδ).1) fun δ δ' hδ hδ' he => by
    rw [← (hIv δ hδ).2, ← (hIv δ' hδ').2, he]

end IsDegSys

end ADPlus
