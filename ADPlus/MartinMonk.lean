import ADPlus.FlipSets
import ADPlus.DependentChoice

/-!
# The Wadge order is wellfounded

Martin's theorem (Larson, *Extensions of the Axiom of Determinacy*, Theorem 2.9 and Corollary 2.10):
in a model of ZF + `AD` + `DC_ℝ`, every nonempty set of sets of reals has a minimal element in the
Wadge order (`AD.wadge_wellfounded`).

Suppose a nonempty set `S` has no minimal element, and fix `C₀ ∈ S`. If `B'` is strictly below `B`,
player I wins the games for `B`, `B'` and for `B` and the complement of `B'`, by strategies `s'` and
`t'`. `DC_ℝ` is applied to the set of triples `⟨B, ⟨s, t⟩⟩` with `B ∈ S` below `C₀`, which is an
image of the reals, and to the relation "`s'` and `t'` win the two games for `B` and `B'`" between
`⟨B, ⟨s, t⟩⟩` and `⟨B', ⟨s', t'⟩⟩`. The resulting sequence gives a flip family
(`exists_flipFamily`): for `a ⊆ ω` let all strategies play against each other simultaneously, where
`n ∈ a` decides which of the two strategies is used at the `n`th place. This contradicts
`AD.not_isFlipFamily`. -/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Continuity form of `WLE`, for the definability tactic. -/
lemma wle_definable : ℒₛₑₜ-relation[M] WLE := by
  have : ℒₛₑₜ-relation[M] (fun A B => ∃ f ∈ ((ω : M) ^ (ω : M)) ^ ((ω : M) ^ (ω : M)), Cont f ∧
      ∀ x, x ∈ A ↔ x ∈ (ω : M) ^ (ω : M) ∧ f ‘ x ∈ B) := by definability
  exact this.of_iff fun v => wadgeLE_iff

lemma wle_left_definable {C : M} : ℒₛₑₜ-predicate (fun B => WLE B C) := by
  have := wle_definable (M := M)
  definability

/-! ### Simultaneous responses -/

/-- For a sequence `t` of reals, the sequence of the values of its terms at `n + 1`. -/
noncomputable def column (t n : M) : M :=
  {p ∈ (ω : M) ×ˢ (ω : M) ; ∃ i ∈ domain t, p = ⟨i, (t ‘ i) ‘ (succ n)⟩ₖ}

lemma mem_column_iff {t n p : M} : p ∈ column t n ↔
    p ∈ (ω : M) ×ˢ (ω : M) ∧ ∃ i ∈ domain t, p = ⟨i, (t ‘ i) ‘ (succ n)⟩ₖ := by
  simp only [column, mem_sep_iff]

instance column_definable : ℒₛₑₜ-function₂[M] column := by
  have : ℒₛₑₜ-relation₃[M] (fun a t n => ∀ p, p ∈ a ↔ p ∈ (ω : M) ×ˢ (ω : M) ∧
    ∃ i ∈ domain t, p = ⟨i, (t ‘ i) ‘ (succ n)⟩ₖ) := by definability
  refine this.of_iff fun v => ?_
  simp only [mem_ext_iff (x := v 0), mem_column_iff]
  exact Iff.rfl

/-- Given a real `u(n)` for each `n`, there is a sequence `Y` of reals such that `Y(n)` is the
response `LI c (u n) (Y(n + 1))` to the next term, for all `n` simultaneously. The digit `k` of the
response depends only on the first `k` digits of `Y(n + 1)`, so that this is a recursion on `k`. -/
theorem exists_responses {c : M} (hc : c ∈ (ω : M) ^ finSeq (ω : M)) (u : M → M)
    (hu : ℒₛₑₜ-function₁ u) (huR : ∀ n ∈ (ω : M), u n ∈ (ω : M) ^ (ω : M)) :
    ∃ Y ∈ ((ω : M) ^ (ω : M)) ^ (ω : M), ∀ n ∈ (ω : M), Y ‘ n = LI c (u n) (Y ‘ (succ n)) := by
  let R : M := (ω : M) ^ (ω : M)
  -- the `k`th digits of all terms, computed from the earlier digits
  let g : M → M := fun t => {p ∈ (ω : M) ×ˢ (ω : M) ; ∃ n, p = ⟨n, (u n) ‘ (c ‘ (column t n))⟩ₖ}
  have hg : ∀ t p, p ∈ g t ↔ p ∈ (ω : M) ×ˢ (ω : M) ∧
      ∃ n, p = ⟨n, (u n) ‘ (c ‘ (column t n))⟩ₖ := fun t p => by simp only [g, mem_sep_iff]
  have hgd : ℒₛₑₜ-function₁ g := by
    have : ℒₛₑₜ-relation (fun a t : M => ∀ p, p ∈ a ↔ p ∈ (ω : M) ×ˢ (ω : M) ∧
      ∃ n, p = ⟨n, (u n) ‘ (c ‘ (column t n))⟩ₖ) := by clear * - hu; definability
    refine this.of_iff fun v => ?_
    simp only [mem_ext_iff (x := v 0), hg]
    exact Iff.rfl
  have hcol : ∀ k ∈ (ω : M), ∀ t ∈ R ^ k, ∀ n ∈ (ω : M), column t n ∈ (ω : M) ^ k ∧
      ∀ i ∈ k, (column t n) ‘ i = (t ‘ i) ‘ (succ n) := by
    intro k hk t ht n hn
    have hdom := domain_eq_of_mem_function ht
    have hkω := subset_omega_of_mem k hk
    have hv : ∀ i ∈ k, (t ‘ i) ‘ (succ n) ∈ (ω : M) := fun i hi =>
      value_mem (value_mem ht hi) (ω_succ_closed hn)
    have hmem : ∀ i ∈ k, ⟨i, (t ‘ i) ‘ (succ n)⟩ₖ ∈ column t n := fun i hi =>
      mem_column_iff.2 ⟨kpair_mem_iff.2 ⟨hkω i hi, hv i hi⟩, i, hdom ▸ hi, rfl⟩
    have hf : column t n ∈ (ω : M) ^ k := by
      refine mem_function.intro (fun p hp => ?_) fun i hi => ⟨_, hmem i hi, fun y hy => ?_⟩
      · obtain ⟨hp, i, hi, rfl⟩ := mem_column_iff.1 hp
        exact kpair_mem_iff.2 ⟨hdom ▸ hi, (kpair_mem_iff.1 hp).2⟩
      · obtain ⟨-, i', -, h⟩ := mem_column_iff.1 hy
        obtain ⟨rfl, h⟩ := kpair_iff.1 h
        exact h
    exact ⟨hf, fun i hi => value_eq hf (hmem i hi)⟩
  have hgv : ∀ k ∈ (ω : M), ∀ t ∈ R ^ k, g t ∈ R ∧
      ∀ n ∈ (ω : M), (g t) ‘ n = (u n) ‘ (c ‘ (column t n)) := by
    intro k hk t ht
    have hval : ∀ n ∈ (ω : M), (u n) ‘ (c ‘ (column t n)) ∈ (ω : M) := fun n hn =>
      value_mem (huR n hn) (value_mem hc (mem_finSeq_iff.2 ⟨k, hk, (hcol k hk t ht n hn).1⟩))
    have hf : g t ∈ R := by
      refine mem_function.intro (fun p hp => ((hg t p).1 hp).1) fun n hn =>
        ⟨_, (hg t _).2 ⟨kpair_mem_iff.2 ⟨hn, hval n hn⟩, n, rfl⟩, fun y hy => ?_⟩
      obtain ⟨-, n', h⟩ := (hg t _).1 hy
      obtain ⟨rfl, h⟩ := kpair_iff.1 h
      exact h
    exact ⟨hf, fun n hn => value_eq hf ((hg t _).2 ⟨kpair_mem_iff.2 ⟨hn, hval n hn⟩, n, rfl⟩)⟩
  obtain ⟨G, hG, hGr⟩ := exists_graph (X := finSeq R) (Y := R) g hgd fun t ht => by
    obtain ⟨k, hk, htk⟩ := mem_finSeq_iff.1 ht
    exact (hgv k hk t htk).1
  obtain ⟨p, hp, hpG⟩ := exists_play_following hG
  have hpk : ∀ k ∈ (ω : M), ∀ n ∈ (ω : M), (p ‘ k) ‘ n = (u n) ‘ (c ‘ (column (p ↾ k) n)) :=
    fun k hk n hn => by
      obtain ⟨hfs, h⟩ := hpG k hk
      rw [h, value_eq hG ((hGr _ _).2 ⟨hfs, rfl⟩)]
      exact (hgv k hk _ (restrict_mem_function hp hk)).2 n hn
  -- `Y(n)(k) = p(k)(n)`
  have hrow : ∀ n ∈ (ω : M), ∃ y ∈ R, ∀ k ∈ (ω : M), y ‘ k = (p ‘ k) ‘ n := fun n hn => by
    obtain ⟨y, hy, hyr⟩ := exists_graph (X := (ω : M)) (Y := (ω : M)) (fun k => (p ‘ k) ‘ n)
      (by clear * -; definability) fun k hk => value_mem (value_mem hp hk) hn
    exact ⟨y, hy, fun k hk => value_eq hy ((hyr _ _).2 ⟨hk, rfl⟩)⟩
  obtain ⟨Y, hY⟩ := separation_exists ((ω : M) ×ˢ R)
    (fun q => ∃ n y, q = ⟨n, y⟩ₖ ∧ ∀ k ∈ (ω : M), y ‘ k = (p ‘ k) ‘ n) (by clear * -; definability)
  have hY' : ∀ n y, ⟨n, y⟩ₖ ∈ Y ↔ (n ∈ (ω : M) ∧ y ∈ R) ∧ ∀ k ∈ (ω : M), y ‘ k = (p ‘ k) ‘ n :=
    fun n y => by
      rw [hY, kpair_mem_iff]
      refine and_congr_right fun _ => ⟨?_, fun h => ⟨n, y, rfl, h⟩⟩
      rintro ⟨n', y', h, h'⟩
      obtain ⟨rfl, rfl⟩ := kpair_iff.1 h
      exact h'
  have hYf : Y ∈ R ^ (ω : M) := mem_function.intro (fun q hq => ((hY q).1 hq).1) fun n hn => by
    obtain ⟨y, hy, h⟩ := hrow n hn
    refine ⟨y, (hY' _ _).2 ⟨⟨hn, hy⟩, h⟩, fun y' hy' => ?_⟩
    obtain ⟨⟨-, hy'R⟩, h'⟩ := (hY' _ _).1 hy'
    exact play_ext hy'R hy fun k hk => by rw [h' k hk, h k hk]
  have hYv : ∀ n ∈ (ω : M), ∀ k ∈ (ω : M), (Y ‘ n) ‘ k = (p ‘ k) ‘ n := fun n hn =>
    ((hY' _ _).1 (kpair_value_mem hYf hn)).2
  refine ⟨Y, hYf, fun n hn => eq_LI (value_mem hYf hn) fun k hk => ?_⟩
  have hsn := ω_succ_closed hn
  have hpr := restrict_mem_function hp hk
  have hcv := hcol k hk _ hpr n hn
  have hYr := restrict_mem_function (value_mem hYf hsn) hk
  rw [hYv n hn k hk, hpk k hk n hn]
  congr 2
  refine function_ext hcv.1 hYr fun i hi m _ him => ?_
  have hiω := subset_omega_of_mem k hk i hi
  refine kpair_mem_restrict_iff.2 ⟨?_, hi⟩
  rw [← value_eq hcv.1 him, hcv.2 i hi, value_restrict hp hk hi, ← hYv _ hsn i hiω]
  exact kpair_value_mem (value_mem hYf hsn) hiω

/-- Two sequences of responses agree from `i` on, if the same reals `u(n)` are used from `i` on. -/
lemma responses_agree {c Y Y' i : M} {u u' : M → M}
    (hY : Y ∈ ((ω : M) ^ (ω : M)) ^ (ω : M)) (hY' : Y' ∈ ((ω : M) ^ (ω : M)) ^ (ω : M))
    (h : ∀ n ∈ (ω : M), Y ‘ n = LI c (u n) (Y ‘ (succ n)))
    (h' : ∀ n ∈ (ω : M), Y' ‘ n = LI c (u' n) (Y' ‘ (succ n)))
    (huu : ∀ n ∈ (ω : M), i ⊆ n → u n = u' n) (n : M) (hn : n ∈ (ω : M)) (hin : i ⊆ n) :
    Y ‘ n = Y' ‘ n := by
  have key : ∀ k ∈ (ω : M), ∀ n ∈ (ω : M), i ⊆ n → Agree (Y ‘ n) (Y' ‘ n) k := by
    apply naturalNumber_induction
    · unfold Agree; clear * -; definability
    · intro n _ _ j hj; simp [zero_def] at hj
    · intro k hk ih n hn hin
      have hsn := ω_succ_closed hn
      have hYn := h n hn
      have hYn' := h' n hn
      rw [← huu n hn hin] at hYn'
      have := LI_agree (c := c) (t := u n) (value_mem hY hsn) (value_mem hY' hsn)
        (hYn ▸ value_mem hY hn) (hYn' ▸ value_mem hY' hn) hk
        (ih (succ n) hsn (subset_trans hin (by simp)))
      rwa [← hYn, ← hYn'] at this
  exact play_ext (value_mem hY hn) (value_mem hY' hn) fun k hk =>
    key (succ k) (ω_succ_closed hk) n hn hin k (mem_succ_self k)

/-! ### Martin's theorem -/

/-- An infinite sequence `b(0), b(1), …` of sets of reals together with strategies `s(n)`, `t(n)`
for player I in the two games for `b(n)` and `b(n + 1)` gives a flip family. -/
lemma exists_flipFamily {c : M} (hc : c ∈ (ω : M) ^ finSeq (ω : M)) (b s t : M → M)
    (hb : ℒₛₑₜ-function₁ b) (hs : ℒₛₑₜ-function₁ s) (ht : ℒₛₑₜ-function₁ t)
    (hsR : ∀ n ∈ (ω : M), s n ∈ (ω : M) ^ (ω : M)) (htR : ∀ n ∈ (ω : M), t n ∈ (ω : M) ^ (ω : M))
    (hwin : ∀ n ∈ (ω : M), ∀ w ∈ (ω : M) ^ (ω : M),
      (LI c (s n) w ∈ b n ↔ w ∉ b (succ n)) ∧ (LI c (t n) w ∈ b n ↔ w ∈ b (succ n))) :
    ∃ F : M, IsFlipFamily F := by
  classical
  let R : M := (ω : M) ^ (ω : M)
  -- `Y` is the sequence of responses determined by the set `a`
  let Resp : M → M → Prop := fun a Y => ∀ n ∈ (ω : M),
    (n ∈ a → Y ‘ n = LI c (t n) (Y ‘ (succ n))) ∧ (n ∉ a → Y ‘ n = LI c (s n) (Y ‘ (succ n)))
  have hResp : ℒₛₑₜ-relation Resp := by unfold Resp; clear * - hs ht; definability
  have hif : ∀ a Y, Resp a Y → ∀ n ∈ (ω : M),
      Y ‘ n = LI c (if n ∈ a then t n else s n) (Y ‘ (succ n)) := fun a Y h n hn => by
    split_ifs with hna; exacts [(h n hn).1 hna, (h n hn).2 hna]
  have hex : ∀ a : M, ∃ Y ∈ R ^ (ω : M), Resp a Y := fun a => by
    obtain ⟨Y, hY, h⟩ := exists_responses hc (fun n => if n ∈ a then t n else s n)
      (by
        change ℒₛₑₜ-relation (fun y n : M => y = if n ∈ a then t n else s n)
        simp only [eq_ite_iff]
        clear * - hs ht; definability)
      fun n hn => by split_ifs; exacts [htR n hn, hsR n hn]
    exact ⟨Y, hY, fun n hn => ⟨fun h' => by simpa [h'] using h n hn,
      fun h' => by simpa [h'] using h n hn⟩⟩
  obtain ⟨F, hF⟩ := separation_exists (℘ (ω : M))
    (fun a => ∃ Y ∈ R ^ (ω : M), Resp a Y ∧ Y ‘ 0 ∈ b 0) (by clear * - hResp; definability)
  refine ⟨F, fun a ha i hi hia => ?_⟩
  obtain ⟨Y, hY, hYr⟩ := hex a
  obtain ⟨Y', hY', hYr'⟩ := hex (insert i a)
  have hins : insert i a ⊆ (ω : M) := fun k hk => by
    rcases mem_insert.1 hk with rfl | hk; exacts [hi, ha k hk]
  -- the sequence of responses is unique
  have hu : ∀ a' : M, ∀ Z ∈ R ^ (ω : M), ∀ Z' ∈ R ^ (ω : M),
      Resp a' Z → Resp a' Z' → Z ‘ 0 = Z' ‘ 0 :=
    fun a' Z hZ Z' hZ' h h' => responses_agree (i := 0) hZ hZ' (hif a' Z h) (hif a' Z' h')
      (fun _ _ _ => rfl) 0 zero_mem_ω (subset_refl _)
  have hmem : ∀ a' ⊆ (ω : M), ∀ Z ∈ R ^ (ω : M), Resp a' Z → (a' ∈ F ↔ Z ‘ 0 ∈ b 0) :=
    fun a' ha' Z hZ h => by
      rw [hF, mem_power_iff, and_iff_right ha']
      constructor
      · rintro ⟨Z', hZ', h', h0⟩; rwa [hu a' Z hZ Z' hZ' h h']
      · intro h0; exact ⟨Z, hZ, h, h0⟩
  rw [hmem a ha Y hY hYr, hmem _ hins Y' hY' hYr']
  -- above `i` the two sequences agree
  have hsi := ω_succ_closed hi
  have hag : Y ‘ (succ i) = Y' ‘ (succ i) := responses_agree (i := succ i) hY hY' (hif a Y hYr)
    (hif _ Y' hYr') (fun n hn hin => by
      have hni : n ≠ i := fun h => mem_irrefl i (hin i (by simp) |> (h ▸ ·))
      simp [hni]) (succ i) hsi (subset_refl _)
  have hYR := value_mem hY hsi
  -- at `i` the membership is reversed
  have hati : Y ‘ i ∈ b i ↔ Y' ‘ i ∉ b i := by
    rw [(hYr i hi).2 hia, (hYr' i hi).1 (by simp), ← hag, (hwin i hi _ hYR).1, (hwin i hi _ hYR).2]
  -- and this propagates down to `0`
  have hdown : ∀ n ∈ (ω : M), n ∈ succ i → (Y ‘ n ∈ b n ↔ Y' ‘ n ∉ b n) →
      (Y ‘ 0 ∈ b 0 ↔ Y' ‘ 0 ∉ b 0) := by
    apply naturalNumber_induction
    · clear * - hb; definability
    · exact fun _ h => h
    · intro n hn ih hni h
      have hio : IsOrdinal (succ i) := IsOrdinal.nat hsi
      have hlt : n ∈ succ i := hio.transitive _ hni _ (mem_succ_self n)
      have hne : n ≠ i := by
        rintro rfl
        rcases mem_succ_iff.1 hni with h' | h'
        · exact ne_succ _ h'.symm
        · exact mem_asymm h' (mem_succ_self _)
      have hsn := ω_succ_closed hn
      refine ih hlt ?_
      have hw := hwin n hn _ (value_mem hY hsn)
      have hw' := hwin n hn _ (value_mem hY' hsn)
      by_cases hna : n ∈ a
      · rw [(hYr n hn).1 hna, (hYr' n hn).1 (by simp [hna]), hw.2, hw'.2]; exact h
      · have hna' : n ∉ insert i a := by simp [hna, hne]
        rw [(hYr n hn).2 hna, (hYr' n hn).2 hna', hw.1, hw'.1, not_not]
        exact ⟨fun h₁ => by by_contra h₂; exact h₁ (h.2 h₂), fun h₁ h₂ => h.1 h₂ h₁⟩
  exact hdown i hi (mem_succ_self i) hati

/-- `A` is strictly below `B` in the Wadge order. -/
def WLT (A B : M) : Prop := WLE A B ∧ ¬ WLE B A

/-- If `B'` is strictly below `B`, player I wins the games for `B`, `B'` and for `B` and the
complement of `B'`. -/
lemma WLT.strategies (hM : M ⊨ ZF) (hAD : AD M) {c : M} (hc : c ∈ (ω : M) ^ finSeq (ω : M))
    (hci : ∀ s ∈ finSeq (ω : M), ∀ t ∈ finSeq (ω : M), c ‘ s = c ‘ t → s = t) {B B' : M}
    (hB : B ⊆ (ω : M) ^ (ω : M)) (h : WLT B' B) :
    ∃ s ∈ (ω : M) ^ (ω : M), ∃ t ∈ (ω : M) ^ (ω : M), ∀ w ∈ (ω : M) ^ (ω : M),
      (LI c s w ∈ B ↔ w ∉ B') ∧ (LI c t w ∈ B ↔ w ∈ B') := by
  have hcc : ((ω : M) ^ (ω : M)) \ (((ω : M) ^ (ω : M)) \ B) = B := by
    ext x; simp only [mem_sdiff_iff]
    exact ⟨fun ⟨hx, h⟩ => by by_contra h'; exact h ⟨hx, h'⟩, fun hx => ⟨hB x hx, fun h => h.2 hx⟩⟩
  have hB' := h.1.subset
  have hcc' : ((ω : M) ^ (ω : M)) \ (((ω : M) ^ (ω : M)) \ B') = B' := by
    ext x; simp only [mem_sdiff_iff]
    exact ⟨fun ⟨hx, h⟩ => by by_contra h'; exact h ⟨hx, h'⟩, fun hx => ⟨hB' x hx, fun h => h.2 hx⟩⟩
  rcases hAD.wadge_game hM hc hci B' hB with ⟨s, hs, hsw⟩ | h'
  · rcases hAD.wadge_game hM hc hci (((ω : M) ^ (ω : M)) \ B') hB with ⟨t, ht, htw⟩ | h'
    · refine ⟨s, hs, t, ht, fun w hw => ⟨(hsw w hw).2, ?_⟩⟩
      rw [(htw w hw).2]; simp [hw]
    · -- `B ≤ R \ B' ≤ R \ B ≤ B'`
      have h₁ : WLE (((ω : M) ^ (ω : M)) \ B) B' := by
        have := h'.compl; rwa [hcc'] at this
      exact absurd ((h'.trans h.1.compl).trans h₁) h.2
  · exact absurd h' h.2

/-- **Martin's theorem.** In a model of ZF + `AD` + `DC_ℝ`, every nonempty set of sets of reals has
a minimal element in the Wadge order. -/
theorem AD.wadge_wellfounded (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) {S : M}
    (hS : ∀ B ∈ S, B ⊆ (ω : M) ^ (ω : M)) (hne : ∃ B, B ∈ S) : ∃ B ∈ S, ∀ C ∈ S, ¬ WLT C B := by
  by_contra! hcon
  obtain ⟨C₀, hC₀⟩ := hne
  obtain ⟨c, hc, hci⟩ := exists_injection (M := M)
  let R : M := (ω : M) ^ (ω : M)
  -- triples `⟨B, ⟨s, t⟩⟩` with `B ∈ S` and `B ≤ C₀`
  obtain ⟨S₀, hS₀⟩ := separation_exists S (fun B => WLE B C₀) wle_left_definable
  let X : M := S₀ ×ˢ (R ×ˢ R)
  have hX : IsRealImage X := by
    refine (isRealImage_wle C₀ fun B hB => ((hS₀ B).1 hB).2).image₂
      (isRealImage_reals.image₂ isRealImage_reals (fun x y => ⟨x, y⟩ₖ) (by definability)
        (Z := R ×ˢ R) fun z hz => ?_) (fun x y => ⟨x, y⟩ₖ) (by definability) fun z hz => ?_
    all_goals
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.1 hz
      exact ⟨x, hx, y, hy, rfl⟩
  -- the strategies in the second triple win the games for the two sets
  let Win : M → M → Prop := fun q q' => ∀ w ∈ R,
    (LI c (kpair.π₁ (kpair.π₂ q')) w ∈ kpair.π₁ q ↔ w ∉ kpair.π₁ q') ∧
      (LI c (kpair.π₂ (kpair.π₂ q')) w ∈ kpair.π₁ q ↔ w ∈ kpair.π₁ q')
  have hWin : ℒₛₑₜ-relation Win := by unfold Win; clear * -; definability
  obtain ⟨E, hE⟩ := separation_exists (X ×ˢ X) (fun p => Win (kpair.π₁ p) (kpair.π₂ p))
    (by clear * - hWin; definability)
  have hid := identity_mem_function (ω : M)
  obtain ⟨f, hf, hfE⟩ := hDC.chain hX E
    ⟨⟨C₀, ⟨identity ω, identity ω⟩ₖ⟩ₖ, by
      simp only [X, kpair_mem_iff]
      exact ⟨(hS₀ C₀).2 ⟨hC₀, WLE.refl (hS C₀ hC₀)⟩, hid, hid⟩⟩
    fun q hq => by
      obtain ⟨B, hB, r, hr, rfl⟩ := mem_prod_iff.1 hq
      obtain ⟨hBS, hBC⟩ := (hS₀ B).1 hB
      obtain ⟨B', hB', hlt⟩ := hcon B hBS
      obtain ⟨s, hs, t, ht, h⟩ := hlt.strategies hM hAD hc hci (hS B hBS)
      have hq' : ⟨B', ⟨s, t⟩ₖ⟩ₖ ∈ X := by
        simp only [X, kpair_mem_iff]
        exact ⟨(hS₀ B').2 ⟨hB', hlt.1.trans hBC⟩, hs, ht⟩
      exact ⟨_, hq', (hE _).2 ⟨kpair_mem_iff.2 ⟨hq, hq'⟩, by simpa [Win] using h⟩⟩
  have hfX : ∀ n ∈ (ω : M), kpair.π₁ (kpair.π₂ (f ‘ n)) ∈ R ∧ kpair.π₂ (kpair.π₂ (f ‘ n)) ∈ R :=
    fun n hn => by
      obtain ⟨B, -, r, hr, h⟩ := mem_prod_iff.1 (value_mem hf hn)
      obtain ⟨s, hs, t, ht, rfl⟩ := mem_prod_iff.1 hr
      rw [h]; simpa using ⟨hs, ht⟩
  obtain ⟨F, hF⟩ := exists_flipFamily hc (fun n => kpair.π₁ (f ‘ n))
    (fun n => kpair.π₁ (kpair.π₂ (f ‘ (succ n)))) (fun n => kpair.π₂ (kpair.π₂ (f ‘ (succ n))))
    (by clear * -; definability) (by clear * -; definability) (by clear * -; definability)
    (fun n hn => (hfX _ (ω_succ_closed hn)).1) (fun n hn => (hfX _ (ω_succ_closed hn)).2)
    fun n hn => by simpa [Win] using ((hE _).1 (hfE n hn)).2
  exact hAD.not_isFlipFamily hM F hF

end ADPlus
