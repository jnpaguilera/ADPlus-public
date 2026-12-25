import ADPlus.DefinableUltrafilter

/-!
# An ultrafilter that is split by all undefinable reals

For a real `w` let `pat c w` be the set of all codes `c ‘ t` of finite sequences `t` that have an
entry `succ (c ‘ (w ↾ n))`. These sets are independent. So the sets `a ⊆ ω` in `OD p` that are not
split by `pat c w` for infinitely many reals `w` generate a proper ideal, and there is an
ultrafilter `U` as in `IsUF p U` all of whose members are split by `pat c w` for all reals `w ∉ OD
p` (`exists_split_isUF`): for `a ∈ U` the exceptional reals form a finite set in `OD p`, and the
elements of a finite set of reals in `OD p` are in `OD p` (`OD.of_finite`).
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Elements of finite sets of reals -/

/-- The lexicographic order of the reals. -/
def LexLT (w w' : M) : Prop := ∃ n ∈ (ω : M), w ↾ n = w' ↾ n ∧ w ‘ n ∈ w' ‘ n

instance LexLT.kdefinable {K : Set M} : KDef₂ K (LexLT : M → M → Prop) := by
  unfold LexLT; kdefinability

instance LexLT.definable : ℒₛₑₜ-relation[M] LexLT := KDef.definable (K := (∅ : Set M)) inferInstance

lemma restrict_of_mem {w w' n k : M} (hn : n ∈ (ω : M)) (h : w ↾ n = w' ↾ n) (hk : k ∈ n) :
    w ↾ k = w' ↾ k := by
  have hs := (IsOrdinal.nat hn).transitive _ hk
  rw [← restrict_restrict_of_subset hs, h, restrict_restrict_of_subset hs]

lemma LexLT.irrefl (w : M) : ¬ LexLT w w := fun ⟨_, _, _, h⟩ => mem_irrefl _ h

lemma LexLT.trans {w₁ w₂ w₃ : M} (h₁' : w₁ ∈ (ω : M) ^ (ω : M)) (h₂' : w₂ ∈ (ω : M) ^ (ω : M))
    (h₃' : w₃ ∈ (ω : M) ^ (ω : M)) (h₁ : LexLT w₁ w₂) (h₂ : LexLT w₂ w₃) : LexLT w₁ w₃ := by
  obtain ⟨n, hn, e₁, l₁⟩ := h₁
  obtain ⟨m, hm, e₂, l₂⟩ := h₂
  have := IsOrdinal.nat hn; have := IsOrdinal.nat hm
  rcases IsOrdinal.mem_trichotomy (α := n) (β := m) with h | rfl | h
  · exact ⟨n, hn, e₁.trans (restrict_of_mem hm e₂ h), by
      rw [← agree_of_restrict_eq h₂' h₃' hm e₂ h]; exact l₁⟩
  · exact ⟨n, hn, e₁.trans e₂, (IsOrdinal.nat (value_mem h₃' hn)).transitive _ l₂ _ l₁⟩
  · exact ⟨m, hm, (restrict_of_mem hn e₁ h).trans e₂, by
      rw [agree_of_restrict_eq h₁' h₂' hn e₁ h]; exact l₂⟩

lemma LexLT.total {w w' : M} (h : w ∈ (ω : M) ^ (ω : M)) (h' : w' ∈ (ω : M) ^ (ω : M)) :
    w = w' ∨ LexLT w w' ∨ LexLT w' w := by
  by_cases he : w = w'
  · exact .inl he
  have hex : ∃ n ∈ (ω : M), w ‘ n ≠ w' ‘ n := by
    by_contra! hcon; exact he (play_ext h h' hcon)
  obtain ⟨n₀, hn₀, hne₀⟩ := hex
  obtain ⟨n, ⟨-, ⟨hn, hne⟩, hmin⟩, -⟩ := exists_least_ordinal
    (fun n => n ∈ (ω : M) ∧ w ‘ n ≠ w' ‘ n) (by clear * -; definability)
    ⟨n₀, IsOrdinal.nat hn₀, hn₀, hne₀⟩
  have hr : w ↾ n = w' ↾ n := restrict_eq_of_agree h h' hn fun i hi => by
    by_contra h₁; exact hmin i hi ⟨subset_omega_of_mem n hn i hi, h₁⟩
  have := IsOrdinal.nat (value_mem h hn); have := IsOrdinal.nat (value_mem h' hn)
  rcases IsOrdinal.mem_trichotomy (α := w ‘ n) (β := w' ‘ n) with h₁ | h₁ | h₁
  exacts [.inr (.inl ⟨n, hn, hr, h₁⟩), absurd h₁ hne, .inr (.inr ⟨n, hn, hr.symm, h₁⟩)]

/-- A finite nonempty set of reals has a least element. -/
lemma exists_lexMin (v : M) : ∀ n ∈ (ω : M), ∀ S, S ⊆ (ω : M) ^ (ω : M) → (∃ w, w ∈ S) →
    (∀ w ∈ S, ∃ k ∈ n, v ‘ k = w) → ∃ z ∈ S, ∀ y ∈ S, ¬ LexLT y z := by
  apply naturalNumber_induction
  · definability
  · rintro S - ⟨w, hw⟩ h
    obtain ⟨k, hk, -⟩ := h w hw; exact absurd hk not_mem_empty
  · intro n hn ih S hSR hne hcov
    obtain ⟨S', hS'⟩ := separation_exists S (fun w => ∃ k ∈ n, v ‘ k = w)
      (by clear * -; definability)
    have hlast : ∀ w ∈ S, w = v ‘ n ∨ w ∈ S' := fun w hw => by
      obtain ⟨k, hk, hkw⟩ := hcov w hw
      rcases mem_succ_iff.1 hk with rfl | hk
      exacts [.inl hkw.symm, .inr ((hS' w).2 ⟨hw, k, hk, hkw⟩)]
    by_cases hne' : ∃ w, w ∈ S'
    · obtain ⟨z, hz, hmin⟩ := ih S' (fun w hw => hSR w ((hS' w).1 hw).1) hne' fun w hw =>
        ((hS' w).1 hw).2
      have hzS := ((hS' z).1 hz).1
      by_cases hv : v ‘ n ∈ S ∧ LexLT (v ‘ n) z
      · refine ⟨_, hv.1, fun y hy hlt => ?_⟩
        rcases hlast y hy with rfl | hy'
        · exact LexLT.irrefl _ hlt
        · exact hmin y hy' (hlt.trans (hSR _ hy) (hSR _ hv.1) (hSR _ hzS) hv.2)
      · refine ⟨z, hzS, fun y hy hlt => ?_⟩
        rcases hlast y hy with rfl | hy'
        exacts [hv ⟨hy, hlt⟩, hmin y hy' hlt]
    · obtain ⟨w, hw⟩ := hne
      refine ⟨w, hw, fun y hy hlt => ?_⟩
      have e₁ := (hlast w hw).resolve_right fun h => hne' ⟨_, h⟩
      have e₂ := (hlast y hy).resolve_right fun h => hne' ⟨_, h⟩
      rw [e₁, e₂] at hlt; exact LexLT.irrefl _ hlt

/-- The elements of a finite set of reals in `OD p` are in `OD p`. -/
theorem OD.of_finite {p T v n : M} (hT : T ∈ OD p) (hTR : T ⊆ (ω : M) ^ (ω : M)) (hn : n ∈ (ω : M))
    (hcov : ∀ w ∈ T, ∃ k ∈ n, v ‘ k = w) : ∀ w ∈ T, w ∈ OD p :=
  (OD.isDefClosed p).subset_of_wf (fun _ hα => ordinal_mem_OD p hα) hT LexLT inferInstance
    (fun a ha b hb => LexLT.total (hTR a ha) (hTR b hb))
    fun S hS hne => exists_lexMin v n hn S (subset_trans hS hTR) hne fun w hw => hcov w (hS w hw)

/-! ### An independent family -/

/-- The set of the codes of all `t` with an entry `succ (c ‘ (w ↾ n))`. -/
noncomputable def pat (c w : M) : M := {i ∈ (ω : M) ; ∃ t ∈ finSeq (ω : M), i = c ‘ t ∧
  ∃ k ∈ domain t, ∃ n ∈ (ω : M), t ‘ k = succ (c ‘ (w ↾ n))}

lemma mem_pat_iff {c w i : M} : i ∈ pat c w ↔ i ∈ (ω : M) ∧ ∃ t ∈ finSeq (ω : M), i = c ‘ t ∧
    ∃ k ∈ domain t, ∃ n ∈ (ω : M), t ‘ k = succ (c ‘ (w ↾ n)) := by simp [pat]

instance pat.kdefinable {K : Set M} : KFun₂ K (pat : M → M → M) := by
  have : KDef₃ K (fun a c w : M => ∀ i, i ∈ a ↔ i ∈ (ω : M) ∧ ∃ t ∈ finSeq (ω : M), i = c ‘ t ∧
    ∃ k ∈ domain t, ∃ n ∈ (ω : M), t ‘ k = succ (c ‘ (w ↾ n))) := by kdefinability
  refine KDef.of_iff (Q := _) this fun v => ?_
  simp only [mem_ext_iff (x := v 0), mem_pat_iff]
  exact Iff.rfl

instance pat.definable : ℒₛₑₜ-function₂[M] pat := KDef.definable (K := (∅ : Set M)) inferInstance

/-- An injective function on `{k : l ⊆ k}` with values in `ω` takes arbitrarily large values. -/
lemma exists_large {l : M} (hl : l ∈ (ω : M)) (G : M → M) (hG : ℒₛₑₜ-function₁ G)
    (hi : ∀ k ∈ (ω : M), ∀ k' ∈ (ω : M), l ⊆ k → l ⊆ k' → G k = G k' → k = k') :
    ∀ m ∈ (ω : M), ∃ n ∈ (ω : M), l ⊆ n ∧ ∀ k ∈ (ω : M), n ⊆ k → G k ∉ m := by
  apply naturalNumber_induction
  · clear * - hG; definability
  · exact ⟨l, hl, subset_refl _, fun _ _ _ => not_mem_empty⟩
  · rintro m hm ⟨n, hn, hln, h⟩
    by_cases hex : ∃ k ∈ (ω : M), n ⊆ k ∧ G k = m
    · obtain ⟨k, hk, hnk, hkm⟩ := hex
      have hks : k ⊆ succ k := fun z hz => mem_succ_iff.2 (.inr hz)
      refine ⟨succ k, ω_succ_closed hk, subset_trans hln (subset_trans hnk hks),
        fun k' hk' h' hm' => ?_⟩
      have hnk' := subset_trans hnk (subset_trans hks h')
      rcases mem_succ_iff.1 hm' with h₁ | h₁
      · have := hi k hk k' hk' (subset_trans hln hnk) (subset_trans hln hnk') (hkm.trans h₁.symm)
        exact mem_irrefl k' (h' _ (this ▸ mem_succ_self k))
      · exact h k' hk' hnk' h₁
    · refine ⟨n, hn, hln, fun k hk hnk hm' => ?_⟩
      rcases mem_succ_iff.1 hm' with h₁ | h₁
      exacts [hex ⟨k, hk, hnk, h₁⟩, h k hk hnk h₁]

/-- Finitely many distinct reals are distinguished by their initial segments of some length. -/
lemma exists_separating {W l : M} (hl : l ∈ (ω : M)) (hW : W ∈ ((ω : M) ^ (ω : M)) ^ l)
    (hi : ∀ k ∈ l, ∀ k' ∈ l, W ‘ k = W ‘ k' → k = k') :
    ∃ N ∈ (ω : M), ∀ k ∈ l, ∀ k' ∈ l, (W ‘ k) ↾ N = (W ‘ k') ↾ N → k = k' := by
  have h₁ : ∀ k ∈ (ω : M), ∃ N ∈ (ω : M), ∀ N' ∈ (ω : M), N ⊆ N' → ∀ k' ∈ l, k ∈ l →
      (W ‘ k) ↾ N' = (W ‘ k') ↾ N' → k = k' := fun k _ => by
    refine eventually_forall (fun k' N' => k' ∈ l → k ∈ l → (W ‘ k) ↾ N' = (W ‘ k') ↾ N' → k = k')
      (by clear * -; definability) (fun k' _ => ?_) l hl |>.imp fun N h => ⟨h.1,
        fun N' hN' h' k' hk' => h.2 N' hN' h' k' hk' hk'⟩
    by_cases hc : (k' ∈ l ∧ k ∈ l) ∧ k ≠ k'
    · obtain ⟨⟨hk', hk⟩, hne⟩ := hc
      have hWk := value_mem hW hk; have hWk' := value_mem hW hk'
      obtain ⟨n, hn, hnn⟩ : ∃ n ∈ (ω : M), (W ‘ k) ‘ n ≠ (W ‘ k') ‘ n := by
        by_contra! hcon; exact hne (hi k hk k' hk' (play_ext hWk hWk' hcon))
      exact ⟨succ n, ω_succ_closed hn, fun N' hN' h' _ _ he =>
        absurd (agree_of_restrict_eq hWk hWk' hN' he (h' _ (mem_succ_self n))) hnn⟩
    · exact ⟨0, zero_mem_ω, fun N' _ _ h₁ h₂ _ => by by_contra h₃; exact hc ⟨⟨h₁, h₂⟩, h₃⟩⟩
  obtain ⟨N, hN, h⟩ := eventually_forall (fun k N' => ∀ k' ∈ l, k ∈ l →
    (W ‘ k) ↾ N' = (W ‘ k') ↾ N' → k = k') (by clear * -; definability) h₁ l hl
  exact ⟨N, hN, fun k hk k' hk' => h N hN (subset_refl _) k hk k' hk' hk⟩

/-- **Independence** of the sets `pat c w`. -/
lemma exists_pattern {c W l B m : M} (hc : c ∈ (ω : M) ^ finSeq (ω : M))
    (hci : ∀ s ∈ finSeq (ω : M), ∀ t ∈ finSeq (ω : M), c ‘ s = c ‘ t → s = t)
    (hl : l ∈ (ω : M)) (hW : W ∈ ((ω : M) ^ (ω : M)) ^ l)
    (hi : ∀ k ∈ l, ∀ k' ∈ l, W ‘ k = W ‘ k' → k = k') (hB : B ⊆ l) (hm : m ∈ (ω : M)) :
    ∃ i ∈ (ω : M), i ∉ m ∧ ∀ k ∈ l, i ∈ pat c (W ‘ k) ↔ k ∈ B := by
  classical
  obtain ⟨N, hN, hsep⟩ := exists_separating hl hW hi
  have hWω : ∀ k ∈ l, W ‘ k ∈ (ω : M) ^ (ω : M) := fun k hk => value_mem hW hk
  obtain ⟨τ, hτ, hτv⟩ := exists_graph (X := (ω : M)) (Y := (ω : M))
    (fun k => if k ∈ B then succ (c ‘ ((W ‘ k) ↾ N)) else 0)
    (ite_definable (by clear * -; definability) (by clear * -; definability)
      (by clear * -; definability)) fun k _ => by
        split_ifs with hk
        · exact ω_succ_closed (value_mem hc (restrict_mem_finSeq (hWω k (hB k hk)) hN))
        · exact zero_mem_ω
  have hτB : ∀ k ∈ B, τ ‘ k = succ (c ‘ ((W ‘ k) ↾ N)) := fun k hk => by
    have := value_eq hτ ((hτv _ _).2 ⟨subset_omega_of_mem l hl k (hB k hk), rfl⟩)
    rwa [ite_eq_left hk] at this
  have hτ0 : ∀ k ∈ (ω : M), k ∉ B → τ ‘ k = 0 := fun k hk hkB => by
    have := value_eq hτ ((hτv _ _).2 ⟨hk, rfl⟩)
    rwa [ite_eq_right hkB] at this
  obtain ⟨L, hL, hlL, hbig⟩ := exists_large hl (fun L => c ‘ (τ ↾ L)) (by clear * -; definability)
    (fun k hk k' hk' _ _ h => by
      have := congrArg domain (hci _ (restrict_mem_finSeq hτ hk) _ (restrict_mem_finSeq hτ hk') h)
      rwa [domain_restrict_of_play hτ hk, domain_restrict_of_play hτ hk'] at this) m hm
  have hLf := restrict_mem_finSeq hτ hL
  refine ⟨_, value_mem hc hLf, hbig L hL (subset_refl _), fun k hk => ?_⟩
  rw [mem_pat_iff]
  constructor
  · rintro ⟨-, t, ht, h₁, k', hk', n, hn, h₂⟩
    obtain rfl := hci _ hLf _ ht h₁
    rw [domain_restrict_of_play hτ hL] at hk'
    rw [value_restrict hτ hL hk'] at h₂
    have hkω' := subset_omega_of_mem L hL k' hk'
    by_cases hkB : k' ∈ B
    · rw [hτB k' hkB, succ_inj] at h₂
      have hWk := hWω k hk; have hWk' := hWω k' (hB k' hkB)
      have h₃ := hci _ (restrict_mem_finSeq hWk' hN) _ (restrict_mem_finSeq hWk hn) h₂
      have h₄ := congrArg domain h₃
      rw [domain_restrict_of_play hWk' hN, domain_restrict_of_play hWk hn] at h₄
      subst h₄
      exact hsep k' (hB k' hkB) k hk h₃ ▸ hkB
    · rw [hτ0 k' hkω' hkB] at h₂; exact absurd h₂.symm (succ_ne_zero _)
  · intro hkB
    refine ⟨value_mem hc hLf, _, hLf, rfl, k, ?_, N, hN, ?_⟩
    · rw [domain_restrict_of_play hτ hL]; exact hlL k hk
    · rw [value_restrict hτ hL (hlL k hk), hτB k hkB]

end ADPlus
