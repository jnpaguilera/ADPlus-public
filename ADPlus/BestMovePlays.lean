import ADPlus.BestMoves

/-!
# The plays for part (b) of Lemma P

`exists_plays_best`: the infinitely many plays that are used to show that best moves win.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### The plays -/

open Classical in
/-- The rule for `exists_plays_best`: `x_k` begins like `x`; in the comparison game of `x_{k+1}` and
`x_k`, which starts after `2k + 1` moves, player `F` follows the strategy `T(k, x_k ↾ (2k + 1))`;
and player I follows `w` in `x_0`. -/
noncomputable def ruleC (d x w T k m X : M) : M :=
  if m ∈ d ‘ k then x ‘ m else if m ∈ (odds : M) then
    (T ‘ ⟨k, (X ‘ k) ↾ (succ (d ‘ k))⟩ₖ) ‘ ((mix (X ‘ (succ k)) (X ‘ k)) ↾ (succ m)) else
  if k = 0 then w ‘ ((X ‘ k) ↾ m) else
    (T ‘ ⟨⋃ˢ k, (X ‘ (⋃ˢ k)) ↾ (succ (d ‘ (⋃ˢ k)))⟩ₖ) ‘ ((mix (X ‘ k) (X ‘ (⋃ˢ k))) ↾ (succ m))

lemma ruleC_kdefinable (d x w T : M) :
    KFun₃ (Set.univ : Set M) (fun k m X => ruleC d x w T k m X) := by
  have h₀ := mix_kdefinable (M := M)
  have h₁ := kelem_univ d; have h₂ := kelem_univ x; have h₃ := kelem_univ w
  have h₄ := kelem_univ T; have h₆ := kelem_univ (odds : M)
  change KDef (Set.univ : Set M) (k := 4) fun v => v 0 = ruleC d x w T (v 1) (v 2) (v 3)
  simp only [ruleC, eq_ite_iff]
  kdefinability

lemma sUnion_mem_ω {i : M} (hi : i ∈ (ω : M)) : ⋃ˢ i ∈ (ω : M) := by
  rcases zero_or_succ i hi with rfl | ⟨j, hj, rfl⟩
  · rw [zero_def, show ⋃ˢ (∅ : M) = ∅ by simp, ← zero_def]; exact zero_mem_ω
  · rw [sUnion_succ (IsOrdinal.nat hj)]; exact hj

lemma sub_of_not_mem {k m : M} (hk : k ∈ (ω : M)) (hm : m ∈ (ω : M)) (h : m ∉ k) : k ⊆ m :=
  (nat_subset_or hk hm).resolve_right h

lemma ruleC_mem {Y d x w T k m X : M} (hd : IsDbl d) (hx : x ∈ Y ^ (ω : M))
    (hw : w ∈ Y ^ finSeq Y) (hT : T ∈ (Y ^ finSeq Y) ^ ((ω : M) ×ˢ finSeq Y)) (hk : k ∈ (ω : M))
    (hm : m ∈ (ω : M)) (hX : X ∈ (Y ^ (ω : M)) ^ (ω : M)) : ruleC d x w T k m X ∈ Y := by
  have h₁ := value_mem hX hk
  have h₂ := value_mem hX (ω_succ_closed hk)
  have h₃ := value_mem hX (sUnion_mem_ω hk)
  have hm' := ω_succ_closed hm
  have hTm : ∀ j ∈ (ω : M), T ‘ ⟨j, (X ‘ j) ↾ (succ (d ‘ j))⟩ₖ ∈ Y ^ finSeq Y := fun j hj =>
    value_mem hT (kpair_mem_iff.2 ⟨hj, restrict_mem_finSeq (value_mem hX hj) (hd.mem_ω' hj)⟩)
  simp only [ruleC]
  split_ifs
  · exact value_mem hx hm
  · exact value_mem (hTm k hk) (restrict_mem_finSeq (mix_mem h₂ h₁) hm')
  · exact value_mem hw (restrict_mem_finSeq h₁ hm)
  · exact value_mem (hTm _ (sUnion_mem_ω hk)) (restrict_mem_finSeq (mix_mem h₁ h₃) hm')

lemma ruleC_dep (hM : M ⊨ ZF) {Y d x w T k m X X' : M} (hd : IsDbl d) (hk : k ∈ (ω : M))
    (hm : m ∈ (ω : M)) (hX : X ∈ (Y ^ (ω : M)) ^ (ω : M)) (hX' : X' ∈ (Y ^ (ω : M)) ^ (ω : M))
    (hag : ∀ k' ∈ (ω : M), ∀ m' ∈ (ω : M), Dep k' m' k m → (X ‘ k') ‘ m' = (X' ‘ k') ‘ m') :
    ruleC d x w T k m X = ruleC d x w T k m X' := by
  have h₁ := value_mem hX hk
  have h₂ := value_mem hX (ω_succ_closed hk)
  have h₁' := value_mem hX' hk
  have h₂' := value_mem hX' (ω_succ_closed hk)
  have hm' := ω_succ_closed hm
  have hsub := subset_omega_of_mem m hm
  have hmo := IsOrdinal.nat hm
  have hlt : ∀ i ∈ (ω : M), ∀ j ∈ m, (X ‘ i) ‘ j = (X' ‘ i) ‘ j := fun i hi j hj =>
    hag i hi j (hsub j hj) (.inl hj)
  have hpos : ∀ i ∈ (ω : M), succ (d ‘ i) ⊆ m →
      (X ‘ i) ↾ (succ (d ‘ i)) = (X' ‘ i) ↾ (succ (d ‘ i)) :=
    fun i hi h => restrict_eq_of_agree (value_mem hX hi) (value_mem hX' hi) (hd.mem_ω' hi)
      fun j hj => hlt i hi j (h j hj)
  simp only [ruleC]
  split_ifs with c₁ c₂ c₃
  · rfl
  · have hdm := sub_of_not_mem (hd.mem_ω hk) hm c₁
    have hdm' : d ‘ k ∈ m := by
      have := IsOrdinal.nat (hd.mem_ω hk)
      rcases IsOrdinal.subset_iff.1 hdm with h | h
      · exact absurd (h ▸ hd.even hM k hk) (not_evens_of_odds c₂)
      · exact h
    have hkm : k ∈ m := by
      have := IsOrdinal.nat hk; have := IsOrdinal.nat (hd.mem_ω hk)
      rcases IsOrdinal.subset_iff.1 (hd.self_sub k hk) with h | h
      · exact h ▸ hdm'
      · exact hmo.transitive _ hdm' _ h
    rw [hpos k hk fun j hj => by
      rcases mem_succ_iff.1 hj with rfl | hj
      exacts [hdm', hdm j hj]]
    congr 1
    refine mix_restrict_eq h₂ h₁ h₂' h₁' hm' (fun j hj _ => ?_) fun j hj he => ?_
    · rcases mem_succ_iff.1 hj with rfl | hj
      · exact hag _ (ω_succ_closed hk) _ hm (.inr ⟨rfl, .inr ⟨c₂, hkm, rfl⟩⟩)
      · exact hlt _ (ω_succ_closed hk) j hj
    · rcases mem_succ_iff.1 hj with rfl | hj
      · exact absurd he (not_evens_of_odds c₂)
      · exact hlt _ hk j hj
  · rw [restrict_eq_of_agree h₁ h₁' hm fun j hj => hlt _ hk j hj]
  · obtain ⟨k', hk', rfl⟩ := (zero_or_succ k hk).resolve_left c₃
    rw [sUnion_succ (IsOrdinal.nat hk')]
    have he := (evens_or_odds hm).resolve_right c₂
    have h₃ := value_mem hX hk'
    have h₃' := value_mem hX' hk'
    have hdm := sub_of_not_mem (hd.mem_ω hk) hm c₁
    rw [hd.succ k' hk'] at hdm
    rw [hpos k' hk' fun j hj => hdm j (mem_succ_iff.2 (.inr hj))]
    congr 1
    refine mix_restrict_eq h₁ h₃ h₁' h₃' hm' (fun j hj ho => ?_) fun j hj _ => ?_
    · rcases mem_succ_iff.1 hj with rfl | hj
      · exact absurd ho c₂
      · exact hlt _ hk j hj
    · rcases mem_succ_iff.1 hj with rfl | hj
      · exact hag _ hk' _ hm (.inr ⟨rfl, .inl ⟨he, rfl⟩⟩)
      · exact hlt _ hk' j hj

/-- The plays `x_k = X(k)` of part (b) of Lemma P. -/
theorem exists_plays_best (hM : M ⊨ ZF) {Y d x w T : M} (hd : IsDbl d) (hx : x ∈ Y ^ (ω : M))
    (hw : w ∈ Y ^ finSeq Y) (hT : T ∈ (Y ^ finSeq Y) ^ ((ω : M) ×ˢ finSeq Y)) :
    ∃ X ∈ (Y ^ (ω : M)) ^ (ω : M), (∀ k ∈ (ω : M), (X ‘ k) ↾ (d ‘ k) = x ↾ (d ‘ k)) ∧
      (∀ m ∈ (ω : M), m ∈ (evens : M) → (X ‘ 0) ‘ m = w ‘ ((X ‘ 0) ↾ m)) ∧
      ∀ k ∈ (ω : M), FollowsF (succ (d ‘ k)) (T ‘ ⟨k, (X ‘ k) ↾ (succ (d ‘ k))⟩ₖ) (X ‘ (succ k))
        (X ‘ k) := by
  obtain ⟨X, hX, hXv⟩ := exists_plays (Y := Y) ⟨_, value_mem hw (empty_mem_finSeq _)⟩
    (fun k m X => ruleC d x w T k m X) (KDef.definable (ruleC_kdefinable d x w T))
    (fun k hk m hm X hX => ruleC_mem hd hx hw hT hk hm hX)
    (fun k hk m hm X hX X' hX' hag => ruleC_dep hM hd hk hm hX hX' hag)
  refine ⟨X, hX, fun k hk => ?_, fun m hm he => ?_, fun k hk m hm hmn => ?_⟩
  · refine restrict_eq_of_agree (value_mem hX hk) hx (hd.mem_ω hk) fun m hm => ?_
    rw [hXv k hk m (subset_omega_of_mem _ (hd.mem_ω hk) m hm)]; simp [ruleC, hm]
  · have ho : m ∉ (odds : M) := fun ho => not_evens_of_odds ho he
    have h0 : m ∉ d ‘ 0 := by rw [hd.zero]; simp [zero_def]
    rw [hXv _ zero_mem_ω m hm]; simp [ruleC, ho, h0]
  · have hk' := ω_succ_closed hk
    have h₁ := value_mem hX hk
    have h₂ := value_mem hX hk'
    have hmd : m ∉ d ‘ k := fun h => hmn (mem_succ_iff.2 (.inr h))
    rcases evens_or_odds hm with he | ho
    · have ho : m ∉ (odds : M) := fun ho => not_evens_of_odds ho he
      have hmd' : m ∉ d ‘ (succ k) := by
        rw [hd.succ k hk]; intro h
        rcases mem_succ_iff.1 h with rfl | h
        · exact ho (hd.odd hM hk)
        · exact hmn h
      rw [mix_even h₁ h₂ hm he, hXv _ hk' m hm]
      simp [ruleC, hmd', ho, succ_ne_zero, sUnion_succ (IsOrdinal.nat hk)]
    · rw [mix_odd h₁ h₂ hm ho, hXv _ hk m hm]
      simp [ruleC, hmd, ho]

end ADPlus
