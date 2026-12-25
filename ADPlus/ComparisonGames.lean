import ADPlus.CountableGames

/-!
# Positions, comparison games

Fix a set `A` of plays, functions `φ_k` on `A` with ordinal values (`φ_k(x) = φ ‘ ⟨k, x⟩`), and a
countable set `Y` of moves.

* `PosI Y A n t`: player I has a winning strategy in the game on `Y` with payoff `A` after the
  position `t` of length `n`.
* The comparison game `H_k(u, v)`: two players `S` and `F` build plays `x ⊇ u` and `y ⊇ v`. At an
  odd stage `i` first `S` plays `x(i)`, then `F` plays `y(i)`; at an even stage first `S` plays
  `y(i)`, then `F` plays `x(i)`. So the moves of `S` form the sequence `mix x y`,
  and those of `F` form `mix y x`. Player `F` wins iff `x ∈ A` and (`y ∉ A` or `φ_k(x) ≤ φ_k(y)`).
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- After the position `t` of length `n` the strategy `s` wins for player I. -/
def WonI (Y A n t s : M) : Prop := ∀ x ∈ Y ^ (ω : M), x ↾ n = t →
  (∀ i ∈ (ω : M), i ∉ n → i ∈ (evens : M) → x ‘ i = s ‘ (x ↾ i)) → x ∈ A

/-- Player I has a winning strategy after the position `t` of length `n`. -/
def PosI (Y A n t : M) : Prop := ∃ s ∈ Y ^ finSeq Y, WonI Y A n t s

/-- Player `F` wins the run `(x, y)` of the comparison game. -/
def WinF (A φ k x y : M) : Prop := x ∈ A ∧ (y ∈ A → φ ‘ ⟨k, y⟩ₖ ∉ φ ‘ ⟨k, x⟩ₖ)

/-- `F` follows `τ` in the run `(x, y)` from stage `n` on. -/
def FollowsF (n τ x y : M) : Prop :=
  ∀ i ∈ (ω : M), i ∉ n → (mix y x) ‘ i = τ ‘ ((mix x y) ↾ (succ i))

/-- `S` follows `ς` in the run `(x, y)` from stage `n` on. -/
def FollowsS (n ς x y : M) : Prop :=
  ∀ i ∈ (ω : M), i ∉ n → (mix x y) ‘ i = ς ‘ ((mix y x) ↾ i)

/-- The strategy `τ` wins the comparison game for `F` after the positions `u`, `v` of length `n`. -/
def WonF (Y A φ k n u v τ : M) : Prop := ∀ x ∈ Y ^ (ω : M), ∀ y ∈ Y ^ (ω : M),
  x ↾ n = u → y ↾ n = v → FollowsF n τ x y → WinF A φ k x y

/-- The strategy `ς` wins the comparison game for `S` after the positions `u`, `v` of length `n`. -/
def WonS (Y A φ k n u v ς : M) : Prop := ∀ x ∈ Y ^ (ω : M), ∀ y ∈ Y ^ (ω : M),
  x ↾ n = u → y ↾ n = v → FollowsS n ς x y → ¬ WinF A φ k x y

/-! ### Definability -/

lemma winF_kdefinable (A φ : M) : KDef₃ (Set.univ : Set M) (WinF A φ) := by
  have h₁ := kelem_univ A; have h₂ := kelem_univ φ
  unfold WinF; kdefinability

lemma winF_definable (A φ : M) : ℒₛₑₜ-relation₃ (WinF A φ) := KDef.definable (winF_kdefinable A φ)

lemma followsF_kdefinable : KDef₄ (Set.univ : Set M) (FollowsF : M → M → M → M → Prop) := by
  have := mix_kdefinable (M := M)
  unfold FollowsF; kdefinability

lemma followsS_kdefinable : KDef₄ (Set.univ : Set M) (FollowsS : M → M → M → M → Prop) := by
  have := mix_kdefinable (M := M)
  unfold FollowsS; kdefinability

lemma wonI_kdefinable (A : M) : KDef₄ (Set.univ : Set M) (fun Y n t s => WonI Y A n t s) := by
  have h₁ := kelem_univ A; have h₂ := kelem_univ (evens : M)
  unfold WonI; kdefinability

lemma posI_kdefinable (A : M) : KDef₃ (Set.univ : Set M) (fun Y n t => PosI Y A n t) := by
  have := wonI_kdefinable A
  have h₁ := kelem_univ A; have h₂ := kelem_univ (evens : M)
  unfold PosI; kdefinability

/-! ### Determinacy -/

lemma agree_below {Y x n t i : M} (hx : x ∈ Y ^ (ω : M)) (hn : n ∈ (ω : M)) (h : x ↾ n = t)
    (hi : i ∈ n) : x ‘ i = t ‘ i := by rw [← h, value_restrict hx hn hi]

/-- Either player I has a winning strategy after `t`, or player II has one. The strategy `τ` of
player II is applied to a sequence `a` that has the same even entries as the play. -/
theorem AD.posI_or (hM : M ⊨ ZF) (hAD : AD M) {Y : M} (hY : ∃ e, Enumerates e Y) (A : M) {n : M}
    (hn : n ∈ (ω : M)) (t : M) : PosI Y A n t ∨ ∃ τ ∈ Y ^ finSeq Y, ∀ a ∈ Y ^ (ω : M),
      ∀ x ∈ Y ^ (ω : M), x ↾ n = t → (∀ i ∈ (ω : M), i ∉ n → i ∈ (evens : M) → a ‘ i = x ‘ i) →
        (∀ i ∈ (ω : M), i ∉ n → i ∈ (odds : M) → x ‘ i = τ ‘ (a ↾ (succ i))) → x ∉ A := by
  rcases hAD.on hM hY (fun a b => ∃ x ∈ Y ^ (ω : M), x ↾ n = t ∧ (∀ i ∈ (ω : M), i ∉ n →
      (i ∈ (evens : M) → x ‘ i = a ‘ i) ∧ (i ∈ (odds : M) → x ‘ i = b ‘ i)) ∧ x ∈ A)
    (by generalize (evens : M) = e; generalize (odds : M) = o; definability) with
    ⟨s, hs, h⟩ | ⟨τ, hτ, h⟩
  · refine .inl ⟨s, hs, fun x hx hxt hf => ?_⟩
    obtain ⟨a, ha, hag⟩ := exists_graph (X := (ω : M)) (Y := Y) (fun i => s ‘ (x ↾ i))
      (by clear * -; definability) fun i hi => value_mem hs (restrict_mem_finSeq hx hi)
    have hav : ∀ i ∈ (ω : M), a ‘ i = s ‘ (x ↾ i) := fun i hi =>
      value_eq ha ((hag _ _).2 ⟨hi, rfl⟩)
    obtain ⟨x', hx', hxt', hv, hA⟩ := h a ha x hx hav
    have : x' = x := play_ext hx' hx fun i hi => by
      by_cases hin : i ∈ n
      · rw [agree_below hx' hn hxt' hin, agree_below hx hn hxt hin]
      · rcases evens_or_odds hi with he | ho
        · rw [(hv i hi hin).1 he, hav i hi, hf i hi hin he]
        · rw [(hv i hi hin).2 ho]
    exact this ▸ hA
  · refine .inr ⟨τ, hτ, fun a ha x hx hxt he ho hA => ?_⟩
    obtain ⟨b, hb, hbg⟩ := exists_graph (X := (ω : M)) (Y := Y) (fun i => τ ‘ (a ↾ (succ i)))
      (by clear * -; definability) fun i hi =>
        value_mem hτ (restrict_mem_finSeq ha (ω_succ_closed hi))
    have hbv : ∀ i ∈ (ω : M), b ‘ i = τ ‘ (a ↾ (succ i)) := fun i hi =>
      value_eq hb ((hbg _ _).2 ⟨hi, rfl⟩)
    exact h a ha b hb hbv ⟨x, hx, hxt, fun i hi hin => ⟨fun h' => (he i hi hin h').symm,
      fun h' => by
      rw [ho i hi hin h', hbv i hi]⟩, hA⟩

/-- The comparison games are determined. -/
theorem AD.compare (hM : M ⊨ ZF) (hAD : AD M) {Y : M} (hY : ∃ e, Enumerates e Y) (A φ k : M) {n : M}
    (hn : n ∈ (ω : M)) (u v : M) : (∃ τ ∈ Y ^ finSeq Y, WonF Y A φ k n u v τ) ∨
      ∃ ς ∈ Y ^ finSeq Y, WonS Y A φ k n u v ς := by
  have hd := winF_definable A φ
  rcases hAD.on hM hY (fun a b => ∃ x ∈ Y ^ (ω : M), ∃ y ∈ Y ^ (ω : M), (x ↾ n = u ∧ y ↾ n = v) ∧
      (∀ i ∈ (ω : M), i ∉ n → x ‘ i = (mix a b) ‘ i ∧ y ‘ i = (mix b a) ‘ i) ∧ ¬ WinF A φ k x y)
    (by clear * - hd; definability) with ⟨s, hs, h⟩ | ⟨τ, hτ, h⟩
  · refine .inr ⟨s, hs, fun x hx y hy hxu hyv hf => ?_⟩
    have hb := mix_mem hy hx
    obtain ⟨a, ha, hag⟩ := exists_graph (X := (ω : M)) (Y := Y) (fun i => s ‘ ((mix y x) ↾ i))
      (by clear * -; definability) fun i hi => value_mem hs (restrict_mem_finSeq hb hi)
    have hav : ∀ i ∈ (ω : M), a ‘ i = s ‘ ((mix y x) ↾ i) := fun i hi =>
      value_eq ha ((hag _ _).2 ⟨hi, rfl⟩)
    obtain ⟨x', hx', y', hy', ⟨hxu', hyv'⟩, hv, hA⟩ := h a ha _ hb hav
    have e₁ : x' = x := play_ext hx' hx fun i hi => by
      by_cases hin : i ∈ n
      · rw [agree_below hx' hn hxu' hin, agree_below hx hn hxu hin]
      · rw [(hv i hi hin).1]
        rcases evens_or_odds hi with he | ho
        · rw [mix_even ha hb hi he, mix_even hy hx hi he]
        · rw [mix_odd ha hb hi ho, hav i hi, ← hf i hi hin, mix_odd hx hy hi ho]
    have e₂ : y' = y := play_ext hy' hy fun i hi => by
      by_cases hin : i ∈ n
      · rw [agree_below hy' hn hyv' hin, agree_below hy hn hyv hin]
      · rw [(hv i hi hin).2]
        rcases evens_or_odds hi with he | ho
        · rw [mix_even hb ha hi he, hav i hi, ← hf i hi hin, mix_even hx hy hi he]
        · rw [mix_odd hb ha hi ho, mix_odd hy hx hi ho]
    rwa [e₁, e₂] at hA
  · refine .inl ⟨τ, hτ, fun x hx y hy hxu hyv hf => ?_⟩
    have ha := mix_mem hx hy
    obtain ⟨b, hb, hbg⟩ := exists_graph (X := (ω : M)) (Y := Y)
      (fun i => τ ‘ ((mix x y) ↾ (succ i))) (by clear * -; definability) fun i hi =>
        value_mem hτ (restrict_mem_finSeq ha (ω_succ_closed hi))
    have hbv : ∀ i ∈ (ω : M), b ‘ i = τ ‘ ((mix x y) ↾ (succ i)) := fun i hi =>
      value_eq hb ((hbg _ _).2 ⟨hi, rfl⟩)
    by_contra hcon
    refine h _ ha b hb hbv ⟨x, hx, y, hy, ⟨hxu, hyv⟩, fun i hi hin => ?_, hcon⟩
    have hbi : b ‘ i = (mix y x) ‘ i := by rw [hbv i hi, hf i hi hin]
    rcases evens_or_odds hi with he | ho
    · rw [mix_even ha hb hi he, mix_even hb ha hi he, hbi, mix_even hy hx hi he,
        mix_even hx hy hi he]
      exact ⟨rfl, rfl⟩
    · rw [mix_odd ha hb hi ho, mix_odd hb ha hi ho, hbi, mix_odd hy hx hi ho, mix_odd hx hy hi ho]
      exact ⟨rfl, rfl⟩

/-! ### Winning positions -/

/-- Winning positions are preserved along runs according to a winning strategy. -/
lemma WonI.restrict {Y A n s x m : M} (h : WonI Y A n (x ↾ n) s) (hx : x ∈ Y ^ (ω : M))
    (hf : ∀ i ∈ (ω : M), i ∉ n → i ∈ (evens : M) → x ‘ i = s ‘ (x ↾ i)) (hm : m ∈ (ω : M))
    (hnm : n ⊆ m) : WonI Y A m (x ↾ m) s := fun x' hx' hxm hf' => by
  refine h x' hx' ?_ fun i hi hin he => ?_
  · rw [← restrict_restrict_of_subset hnm, hxm, restrict_restrict_of_subset hnm]
  · by_cases him : i ∈ m
    · have : x' ↾ i = x ↾ i := by
        have hsub := (IsOrdinal.nat hm).transitive _ him
        rw [← restrict_restrict_of_subset hsub, hxm, restrict_restrict_of_subset hsub]
      rw [this, agree_of_restrict_eq hx' hx hm hxm him]; exact hf i hi hin he
    · exact hf' i hi him he

/-- A sequence of length `n + 1` can be continued to a play. -/
lemma exists_extend {Y y₀ n u : M} (hy₀ : y₀ ∈ Y) (hn : n ∈ (ω : M)) (hu : u ∈ Y ^ n) :
    ∃ x ∈ Y ^ (ω : M), x ↾ n = u := exists_extension hn hu hy₀

/-- After a winning position of even length player I has a move to a winning position. -/
lemma PosI.even {Y A n t : M} (h : PosI Y A n t) (hn : n ∈ (evens : M)) (hnω : n ∈ (ω : M))
    (ht : t ∈ Y ^ n) : ∃ u ∈ Y ^ (succ n), u ↾ n = t ∧ PosI Y A (succ n) u := by
  obtain ⟨s, hs, h⟩ := h
  have hy := value_mem hs (mem_finSeq_iff.2 ⟨n, hnω, ht⟩)
  have hu := append_mem_function ht hy
  refine ⟨_, hu, append_restrict ht hy, s, hs, fun x hx hxu hf => ?_⟩
  have hsn : n ⊆ succ n := fun z hz => mem_succ_iff.2 (.inr hz)
  have hxt : x ↾ n = t := by
    rw [← restrict_restrict_of_subset hsn, hxu, append_restrict ht hy]
  refine h x hx hxt fun i hi hin he => ?_
  by_cases h' : i ∈ succ n
  · obtain rfl := (mem_succ_iff.1 h').resolve_right hin
    rw [agree_below hx (ω_succ_closed hi) hxu (mem_succ_self _), append_value ht hy, hxt]
  · exact hf i hi h' he

/-- After a winning position of odd length every move of player II leads to a winning position. -/
lemma PosI.odd {Y A n x : M} (h : PosI Y A n (x ↾ n))
    (ho : n ∈ (odds : M)) : PosI Y A (succ n) (x ↾ (succ n)) := by
  obtain ⟨s, hs, h⟩ := h
  have hsn : n ⊆ succ n := fun z hz => mem_succ_iff.2 (.inr hz)
  refine ⟨s, hs, fun x' hx' hxu hf => h x' hx' ?_ fun i hi hin he => hf i hi (fun h' => ?_) he⟩
  · rw [← restrict_restrict_of_subset hsn, hxu, restrict_restrict_of_subset hsn]
  · obtain rfl := (mem_succ_iff.1 h').resolve_right hin
    exact not_evens_of_odds ho he

end ADPlus
