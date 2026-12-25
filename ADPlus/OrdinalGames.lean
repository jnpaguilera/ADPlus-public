import ADPlus.ShiftedGames
import ADPlus.Statement

/-!
# `<Θ`-determinacy

`ADReal.ordinalDet`: under `AD_ℝ`, if every set of reals is Suslin, then `<Θ`-determinacy holds, in
the official form used in the definition of `AD⁺`.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M]

section
variable [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Translation of the official definitions -/

lemma isSuslin_iff {A : M} (h : IsSuslin ((ω : M) ^ (ω : M)) A) : ∃ κ T : M, IsOrdinal κ ∧
    ∀ r ∈ (ω : M) ^ (ω : M), r ∈ A ↔ ∃ f, Wit κ T r f := by
  obtain ⟨κ, hκ, w, T, hw, h⟩ := h
  obtain rfl := isOmega_iff.1 hw
  refine ⟨κ, T, isOrd_iff.1 hκ.1, fun r hr => ?_⟩
  have := h r
  simp only [mem_iff_mem, isFunc_iff, isRestr_iff, isOPair_iff] at this
  rw [this]
  constructor
  · rintro ⟨-, f, hf, h'⟩
    refine ⟨f, hf, fun n hn => ?_⟩
    obtain ⟨s, t, q, rfl, rfl, rfl, hq⟩ := h' n hn
    exact hq
  · rintro ⟨f, hf, h'⟩
    exact ⟨hr, f, hf, fun n hn => ⟨_, _, _, rfl, rfl, rfl, h' n hn⟩⟩

lemma contOn_of_isCont {γ h : M} (hh : h ∈ ((ω : M) ^ (ω : M)) ^ (γ ^ (ω : M)))
    (hc : IsCont h (γ ^ (ω : M))) : ContOn γ h := by
  refine ⟨hh, fun p hp n hn => ?_⟩
  obtain ⟨k, hk, h'⟩ := hc ω p n (isOmega_iff.2 rfl) hp hn
  refine ⟨k, hk, fun q hq hqp => ?_⟩
  have := h' q hq (fun i y hi => by
    rw [app_iff, app_iff]
    have e : ∀ x : M, ⟨i, y⟩ₖ ∈ x ↔ ⟨i, y⟩ₖ ∈ x ↾ k := fun x =>
      ⟨fun h => kpair_mem_restrict_iff.2 ⟨h, hi⟩, fun h => (kpair_mem_restrict_iff.1 h).1⟩
    rw [e p, e q, hqp]) (h ‘ p) (h ‘ q) ((h ‘ p) ‘ n) (app_iff.2 (kpair_value_mem hh hp))
    (app_iff.2 (kpair_value_mem hh hq))
  rw [app_iff, app_iff] at this
  exact value_eq (value_mem hh hq) (this.1 (kpair_value_mem (value_mem hh hp) hn))

/-- The composition with the shift is continuous. -/
lemma ContOn.shift {γ h σ : M} (hc : ContOn γ h) (hσ : IsSuccFun σ) :
    ∃ h' : M, ContOn γ h' ∧ ∀ x ∈ γ ^ (ω : M), h' ‘ x = h ‘ (compose σ x) := by
  obtain ⟨h', hh', hv⟩ := exists_graph (X := (γ ^ (ω : M) : M)) (Y := ((ω : M) ^ (ω : M) : M))
    (fun x => h ‘ (compose σ x)) (by clear * -; definability) fun x hx =>
      value_mem hc.1 (hσ.shift_mem hx)
  have hv : ∀ x ∈ γ ^ (ω : M), h' ‘ x = h ‘ (compose σ x) := fun x hx =>
    value_eq hh' ((hv _ _).2 ⟨hx, rfl⟩)
  refine ⟨h', ⟨hh', fun p hp n hn => ?_⟩, hv⟩
  obtain ⟨k, hk, h₁⟩ := hc.2 _ (hσ.shift_mem hp) n hn
  refine ⟨_, ω_succ_closed hk, fun q hq hqp => ?_⟩
  rw [hv q hq, hv p hp]
  refine h₁ _ (hσ.shift_mem hq) (restrict_eq_of_agree (hσ.shift_mem hq) (hσ.shift_mem hp) hk
    fun i hi => ?_)
  have hiω := subset_omega_of_mem k hk i hi
  rw [hσ.shift_value hq hiω, hσ.shift_value hp hiω]
  exact agree_of_restrict_eq hq hp (ω_succ_closed hk) hqp (succ_sub_succ hk hi)

/-! ### The theorem -/

/-- Determinacy of ordinal games, in terms of the operations of the Foundation library. -/
theorem ADReal.ordinal_games (hM : M ⊨ ZF) (hR : ADReal M) {γ π h B B' A : M} (hγ : IsOrdinal γ)
    (hne : ∃ a, a ∈ γ) (hπ : π ∈ γ ^ ((ω : M) ^ (ω : M)))
    (hsurj : ∀ ξ ∈ γ, ∃ r ∈ (ω : M) ^ (ω : M), π ‘ r = ξ) (hc : ContOn γ h)
    (hB' : ∀ r ∈ (ω : M) ^ (ω : M), r ∈ B' ↔ r ∉ B)
    (hS : IsSuslin ((ω : M) ^ (ω : M)) B) (hS' : IsSuslin ((ω : M) ^ (ω : M)) B')
    (hA : ∀ p, p ∈ A ↔ p ∈ γ ^ (ω : M) ∧ h ‘ p ∈ B) :
    (∃ S ∈ γ ^ finSeq γ, ∀ x ∈ γ ^ (ω : M),
      (∀ m ∈ (ω : M), m ∈ (evens : M) → x ‘ m = S ‘ (x ↾ m)) → x ∈ A) ∨
    ∃ S ∈ γ ^ finSeq γ, ∀ x ∈ γ ^ (ω : M),
      (∀ m ∈ (ω : M), m ∈ (odds : M) → x ‘ m = S ‘ (x ↾ m)) → x ∉ A := by
  obtain ⟨j, c, F, hF⟩ := exists_isDegSys (M := M)
  obtain ⟨σ, hσ⟩ := exists_isSuccFun (M := M)
  obtain ⟨κ, T, hκ, hT⟩ := isSuslin_iff hS
  obtain ⟨κ', T', hκ', hT'⟩ := isSuslin_iff hS'
  obtain ⟨h', hc', hv⟩ := hc.shift hσ
  obtain ⟨A', hA'⟩ := separation_exists (γ ^ (ω : M) : M) (fun p => h' ‘ p ∈ B')
    (by clear * -; definability)
  obtain ⟨φ, hφ⟩ := exists_scale hκ hc hT hA
  obtain ⟨φ', hφ'⟩ := exists_scale hκ' hc' hT' hA'
  -- `A'` is the payoff of the shifted game with the roles of the players exchanged
  have hAA : ∀ x ∈ γ ^ (ω : M), x ∈ A' ↔ compose σ x ∉ A := fun x hx => by
    have hs := hσ.shift_mem hx
    rw [hA', hA, hv x hx, hB' _ (value_mem hc.1 hs)]
    exact ⟨fun h₁ h₂ => h₁.2 h₂.2, fun h₁ => ⟨hx, fun h₂ => h₁ ⟨hs, h₂⟩⟩⟩
  have hP : ∀ A : M, ℒₛₑₜ-predicate (fun s => PosI (image π s) A 0 ∅) := fun A => by
    have h₀ := posI_kdefinable A
    have h₁ := kelem_univ π
    exact KDef.definable (K := Set.univ) (KDef₃.comp (P := fun Y n t => PosI Y A n t)
      (by kdefinability) (by kdefinability) (by kdefinability))
  rcases hR.alm_or hM (j := j) (F := F) _ (hP A) with h₁ | h₁
  · exact .inl (hR.integrate hM hF hγ hne hπ hsurj hφ h₁)
  rcases hR.alm_or hM (j := j) (F := F) _ (hP A') with h₂ | h₂
  · obtain ⟨S', hS', hwin⟩ := hR.integrate hM hF hγ hne hπ hsurj hφ' h₂
    exact .inr (exists_strategy_II hM hσ (fun x hx => (hAA x ((hA' x).1 hx).1).1 hx) hS' hwin)
  -- on some countable set player II would win both games
  refine (hF.alm_false ((hF.alm_and h₁ h₂).mono fun s hs ⟨h₁, h₂⟩ => ?_)).elim
  have hY := image_enumerates hπ hs.sub hs.enum
  have hYγ := image_sub hπ hs.sub
  obtain ⟨τ, hτ, hw⟩ := ((hR.ad hM).posI_or hM hY A zero_mem_ω ∅).resolve_left h₁
  obtain ⟨τ', hτ', hw'⟩ := ((hR.ad hM).posI_or hM hY A' zero_mem_ω ∅).resolve_left h₂
  exact not_both hM (hY.elim fun e he => he.nonempty) hσ hτ hτ' (fun x hx =>
    (hAA x (mem_function_of_mem_function_of_subset hx hYγ)).2) hw hw'

end

/-- **`<Θ`-determinacy**: if `AD_ℝ` holds and every set of reals is Suslin, then all games on an
ordinal below `Θ` with a payoff that is the preimage of a set of reals under a continuous function
are determined. -/
theorem ADReal.ordinalDet (hM : M ⊨ ZF) (hR : ADReal M) (hS : AllSuslin M) : OrdinalDet M := by
  intro R γ S h B A hRe hγ hne ⟨π, hπ, hsurj⟩ hSp hh hc hB hA
  have : Nonempty M := ⟨R⟩
  have := ToFoundation.models_ZF hM
  obtain rfl := isReals_iff.1 hRe
  obtain rfl : S = γ ^ (ω : M) := by
    ext p; exact (hSp p).trans isPlay_iff
  have hh := isFunc_iff.1 hh
  have hπ := isFunc_iff.1 hπ
  obtain ⟨B', hB'⟩ := separation_exists ((ω : M) ^ (ω : M) : M) (fun r => r ∉ B)
    (by clear * -; definability)
  have hA' : ∀ p, p ∈ A ↔ p ∈ γ ^ (ω : M) ∧ h ‘ p ∈ B := fun p => (hA p).trans <| by
    refine and_congr_right fun hp => ⟨?_, fun h' => ⟨_, app_iff.2 (kpair_value_mem hh hp), h'⟩⟩
    rintro ⟨x, hx, hxB⟩
    rw [app_iff] at hx
    rw [value_eq hh hx]; exact hxB
  have hfol : ∀ {S p m : M}, S ∈ γ ^ finSeq γ → p ∈ γ ^ (ω : M) → FollowsAt S p m →
      p ‘ m = S ‘ (p ↾ m) := fun hS hp hf => (value_eq hS (kpair_mem_of_followsAt hp hf)).symm
  rcases hR.ordinal_games hM (isOrd_iff.1 hγ) hne hπ (fun ξ hξ => by
      obtain ⟨r, hr, h'⟩ := hsurj ξ hξ
      exact ⟨r, hr, value_eq hπ (app_iff.1 h')⟩) (contOn_of_isCont hh hc)
    (fun r hr => (hB' r).trans (and_iff_right hr)) (hS _ B hRe hB)
    (hS _ B' hRe fun r hr => ((hB' r).1 hr).1) hA' with ⟨S, hS, hwin⟩ | ⟨S, hS, hwin⟩
  · refine .inl ⟨S, isStrategy_iff.2 hS, fun p hp hf => ?_⟩
    have hp := isPlay_iff.1 hp
    exact hwin p hp fun m hm he =>
      hfol hS hp (hf ω m (isOmega_iff.2 rfl) hm (mem_evens_iff.1 he))
  · refine .inr ⟨S, isStrategy_iff.2 hS, fun p hp hf => ?_⟩
    have hp := isPlay_iff.1 hp
    exact hwin p hp fun m hm ho =>
      hfol hS hp (hf ω m (isOmega_iff.2 rfl) hm (mem_odds_iff.1 ho).2)

end ADPlus
