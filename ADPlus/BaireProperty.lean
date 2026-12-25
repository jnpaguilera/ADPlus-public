import ADPlus.Category

/-!
# The property of Baire, from determinacy

The Banach–Mazur game with integer moves. A move `a` in the position `p` leads to the position
`X(p, a)`, so that every move is legal. `AD.comOn_or`: for every set `A` of sequences over a
countable alphabet, either `A` is comeager or its complement is comeager above some finite sequence.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- `X(p, a)` properly extends `p`, and by choice of `a` it extends any given `u ⊇ p`. -/
structure IsExt (Y X : M) : Prop where
  fn : X ∈ finSeq Y ^ (finSeq Y ×ˢ (ω : M))
  lt : ∀ p ∈ finSeq Y, ∀ a ∈ (ω : M), p ⊆ X ‘ ⟨p, a⟩ₖ ∧ domain p ∈ domain (X ‘ ⟨p, a⟩ₖ)
  all : ∀ p ∈ finSeq Y, ∀ u ∈ finSeq Y, p ⊆ u → ∃ a ∈ (ω : M), u ⊆ X ‘ ⟨p, a⟩ₖ

lemma domain_mono {p q : M} (h : p ⊆ q) : domain p ⊆ domain q := fun x hx => by
  obtain ⟨y, hy⟩ := mem_domain_iff.1 hx; exact mem_domain_of_kpair_mem (h _ hy)

lemma exists_isExt {Y : M} (hY : IsAlphabet Y) : ∃ X : M, IsExt Y X := by
  classical
  obtain ⟨y₀, hy₀⟩ := hY.nonempty
  obtain ⟨e, he, hes⟩ := hY.enum
  let F : M → M := fun x => if kpair.π₁ x ⊆ e ‘ (kpair.π₂ x) ∧ e ‘ (kpair.π₂ x) ∈ finSeq Y
    then append (e ‘ (kpair.π₂ x)) y₀ else append (kpair.π₁ x) y₀
  have hF : ℒₛₑₜ-function₁ F := by
    change ℒₛₑₜ-relation (fun y x : M => y = F x)
    simp only [F, eq_ite_iff]; clear * -; definability
  have hFs : ∀ p ∈ finSeq Y, ∀ a, F ⟨p, a⟩ₖ ∈ finSeq Y ∧ p ⊆ F ⟨p, a⟩ₖ ∧
      domain p ∈ domain (F ⟨p, a⟩ₖ) := fun p hp a => by
    simp only [F, kpair.π₁_kpair, kpair.π₂_kpair]
    split_ifs with h
    · have h₁ := append_fs h.2 hy₀
      refine ⟨h₁.1, subset_trans h.1 (append_sub _ _), h₁.2 ▸ ?_⟩
      have h₂ : domain p ⊆ domain (e ‘ a) := domain_mono h.1
      have := IsOrdinal.nat (fs_dom h.2).1; have := IsOrdinal.nat (fs_dom hp).1
      rcases IsOrdinal.subset_iff.1 h₂ with h' | h'
      exacts [h' ▸ mem_succ_self _, mem_succ_iff.2 (.inr h')]
    · have h₁ := append_fs hp hy₀
      exact ⟨h₁.1, append_sub _ _, h₁.2 ▸ mem_succ_self _⟩
  obtain ⟨X, hX, hXr⟩ := exists_graph (X := finSeq Y ×ˢ (ω : M)) (Y := finSeq Y) F hF
    fun x hx => by obtain ⟨p, hp, a, -, rfl⟩ := mem_prod_iff.1 hx; exact (hFs p hp a).1
  have hv : ∀ p ∈ finSeq Y, ∀ a ∈ (ω : M), X ‘ ⟨p, a⟩ₖ = F ⟨p, a⟩ₖ := fun p hp a ha =>
    value_eq hX ((hXr _ _).2 ⟨kpair_mem_iff.2 ⟨hp, ha⟩, rfl⟩)
  refine ⟨X, hX, fun p hp a ha => hv p hp a ha ▸ (hFs p hp a).2, fun p hp u hu hpu => ?_⟩
  obtain ⟨a, ha, hau⟩ := hes u hu
  have hea : e ‘ a = u := value_eq_of_unique hau fun y' hy' => he _ _ _ hy' hau
  refine ⟨a, ha, ?_⟩
  rw [hv p hp a ha]
  simp only [F, kpair.π₁_kpair, kpair.π₂_kpair, hea, hpu, hu, and_self, ite_true]
  exact append_sub _ _

/-- One round against the responder `t`: the opponent moves `w(n)`, the answer is
`t(c(w ↾ (n + 1)))`. Here `w` is a finite or an infinite sequence. -/
noncomputable def round (c X t w n z : M) : M := X ‘ ⟨X ‘ ⟨z, w ‘ n⟩ₖ, t ‘ (c ‘ (w ↾ (succ n)))⟩ₖ

lemma round_definable (c X t : M) : ℒₛₑₜ-function₃ (round c X t) := by unfold round; definability

/-- The sequence of positions from `p₀` in the run in which the opponent plays `w`. -/
def IsRun (Y c X t p₀ w q : M) : Prop := q ∈ finSeq Y ^ (ω : M) ∧ q ‘ 0 = p₀ ∧
  ∀ n ∈ (ω : M), q ‘ (succ n) = round c X t w n (q ‘ n)

lemma isRun_definable (Y c X t p₀ : M) : ℒₛₑₜ-relation (IsRun Y c X t p₀) := by
  unfold IsRun round; definability

lemma value_fs_mem {w n : M} (hw : w ∈ finSeq (ω : M)) : w ‘ n ∈ (ω : M) := by
  obtain ⟨hd, h⟩ := fs_dom hw
  by_cases hn : n ∈ domain w
  · exact value_mem h hn
  · have : w ‘ n = 0 := by
      rw [zero_def]; ext z
      simp only [value, mem_sep_iff, not_mem_empty, iff_false]
      rintro ⟨-, y, -, hy⟩; exact hn (mem_domain_of_kpair_mem hy)
    rw [this]; exact zero_mem_ω

/-- `w` is a finite or infinite sequence of natural numbers. -/
def FinInf (w : M) : Prop := w ∈ finSeq (ω : M) ∨ w ∈ (ω : M) ^ (ω : M)

lemma FinInf.spec {w n : M} (h : FinInf w) (hn : n ∈ (ω : M)) :
    w ‘ n ∈ (ω : M) ∧ w ↾ n ∈ finSeq (ω : M) := by
  rcases h with h | h
  · refine ⟨value_fs_mem h, ?_⟩
    obtain ⟨hd, h'⟩ := fs_dom h
    have := IsOrdinal.nat hd; have := IsOrdinal.nat hn; have := IsFunction.of_mem h'
    rcases IsOrdinal.mem_trichotomy (α := n) (β := domain w) with h₁ | h₁ | h₁
    · exact mem_finSeq_iff.2 ⟨n, hn, restrict_mem_function' h'
        (IsOrdinal.toIsTransitive.transitive _ h₁)⟩
    · rw [h₁, IsFunction.restrict_eq_self _ _ (subset_refl _)]; exact h
    · rwa [IsFunction.restrict_eq_self _ _
        (IsOrdinal.toIsTransitive.transitive _ h₁)]
  · exact ⟨value_mem h hn, restrict_mem_finSeq h hn⟩

section pos
variable {Y c X t p₀ : M} (hc : c ∈ (ω : M) ^ finSeq (ω : M)) (hX : IsExt Y X)
  (ht : t ∈ (ω : M) ^ (ω : M)) (hp₀ : p₀ ∈ finSeq Y)
include hc hX ht

lemma round_mem {w n z : M} (hw : FinInf w) (hn : n ∈ (ω : M)) (hz : z ∈ finSeq Y) :
    round c X t w n z ∈ finSeq Y ∧ z ⊆ round c X t w n z ∧
      domain z ∈ domain (round c X t w n z) := by
  have h₁ := (hw.spec hn).1
  have h₂ := value_mem ht (value_mem hc (hw.spec (ω_succ_closed hn)).2)
  have h₃ := value_mem hX.fn (kpair_mem_iff.2 ⟨hz, h₁⟩)
  have h₄ := hX.lt z hz _ h₁
  have h₅ := hX.lt _ h₃ _ h₂
  refine ⟨value_mem hX.fn (kpair_mem_iff.2 ⟨h₃, h₂⟩), subset_trans h₄.1 h₅.1, ?_⟩
  have := IsOrdinal.nat (fs_dom (value_mem hX.fn (kpair_mem_iff.2 ⟨h₃, h₂⟩))).1
  exact this.transitive _ h₅.2 _ h₄.2

include hp₀

lemma exists_run {w : M} (hw : FinInf w) : ∃ q, IsRun Y c X t p₀ w q := by
  obtain ⟨q, hq, h0, hs⟩ := exists_natRec (X := finSeq Y) (a := p₀) (round c X t w)
    (by unfold round; clear * -; definability) hp₀ fun n hn z hz => (round_mem hc hX ht hw hn hz).1
  exact ⟨q, hq, h0, hs⟩

omit hc hX ht hp₀ in
/-- **Dependence on finite parts**: the position after `n` rounds depends only on `w ↾ n`. -/
lemma run_agree {w w' q q' m : M} (hq : IsRun Y c X t p₀ w q) (hq' : IsRun Y c X t p₀ w' q')
    (h : w ↾ m = w' ↾ m) (hv : ∀ i ∈ m, w ‘ i = w' ‘ i) :
    ∀ n ∈ (ω : M), n ⊆ m → q ‘ n = q' ‘ n := by
  apply naturalNumber_induction
  · clear * -; definability
  · intro _; rw [hq.2.1, hq'.2.1]
  · intro n hn ih hnm
    have hnm' : n ∈ m := hnm n (mem_succ_self n)
    rw [hq.2.2 n hn, hq'.2.2 n hn, ih (subset_trans (by simp) hnm), round, round, hv n hnm',
      ← restrict_restrict_of_subset hnm, h, restrict_restrict_of_subset hnm]

/-- **The position function.** `P(h)` is the position after the finite sequence `h` of moves of the
opponent. -/
theorem exists_pos : ∃ P ∈ finSeq Y ^ finSeq (ω : M), P ‘ ∅ = p₀ ∧
    (∀ h ∈ finSeq (ω : M), ∀ a ∈ (ω : M), P ‘ (append h a) =
      X ‘ ⟨X ‘ ⟨P ‘ h, a⟩ₖ, t ‘ (c ‘ (append h a))⟩ₖ) ∧
    ∀ w ∈ (ω : M) ^ (ω : M), ∀ q, IsRun Y c X t p₀ w q → ∀ n ∈ (ω : M), q ‘ n = P ‘ (w ↾ n) := by
  have hrd := isRun_definable Y c X t p₀
  obtain ⟨P, hP⟩ := separation_exists (finSeq (ω : M) ×ˢ finSeq Y)
    (fun x => ∃ q, IsRun Y c X t p₀ (kpair.π₁ x) q ∧ kpair.π₂ x = q ‘ (domain (kpair.π₁ x)))
    (by clear * - hrd; definability)
  have hP' : ∀ h z, ⟨h, z⟩ₖ ∈ P ↔ (h ∈ finSeq (ω : M) ∧ z ∈ finSeq Y) ∧
      ∃ q, IsRun Y c X t p₀ h q ∧ z = q ‘ (domain h) := fun h z => by rw [hP, kpair_mem_iff]; simp
  have huniq : ∀ h, ∀ q q', IsRun Y c X t p₀ h q → IsRun Y c X t p₀ h q' → ∀ n ∈ (ω : M),
      q ‘ n = q' ‘ n := fun h q q' hq hq' n hn =>
    run_agree hq hq' rfl (fun _ _ => rfl) n hn (subset_refl _)
  have hPf : P ∈ finSeq Y ^ finSeq (ω : M) :=
    mem_function.intro (fun p hp => ((hP p).1 hp).1) fun h hh => by
      obtain ⟨q, hq⟩ := exists_run hc hX ht hp₀ (.inl hh : FinInf h)
      have hd := (fs_dom hh).1
      refine ⟨q ‘ (domain h), (hP' _ _).2 ⟨⟨hh, value_mem hq.1 hd⟩, q, hq, rfl⟩, fun z hz => ?_⟩
      obtain ⟨-, q', hq', rfl⟩ := (hP' _ _).1 hz
      exact huniq h q' q hq' hq _ hd
  have hPv : ∀ h ∈ finSeq (ω : M), ∀ q, IsRun Y c X t p₀ h q → P ‘ h = q ‘ (domain h) :=
    fun h hh q hq => value_eq hPf ((hP' _ _).2 ⟨⟨hh, value_mem hq.1 (fs_dom hh).1⟩, q, hq, rfl⟩)
  -- the general form of the last claim
  have key : ∀ w, FinInf w → ∀ q, IsRun Y c X t p₀ w q → ∀ n ∈ (ω : M), domain (w ↾ n) = n →
      q ‘ n = P ‘ (w ↾ n) := fun w hw q hq n hn hd => by
    have hwn := (hw.spec hn).2
    obtain ⟨q', hq'⟩ := exists_run hc hX ht hp₀ (.inl hwn : FinInf (w ↾ n))
    rw [hPv _ hwn q' hq', hd]
    have hwf : IsFunction w := by
      rcases hw with h | h; exacts [IsFunction.of_mem (fs_dom h).2, IsFunction.of_mem h]
    refine run_agree hq hq' (by rw [restrict_restrict_of_subset (subset_refl _)]) (fun i hi => ?_)
      n hn (subset_refl _)
    obtain ⟨y, hy⟩ := mem_domain_iff.1 (hd ▸ hi)
    rw [value_eq (IsFunction.of_mem (fs_dom hwn).2).mem_function hy,
      value_eq hwf.mem_function (kpair_mem_restrict_iff.1 hy).1]
  refine ⟨P, hPf, ?_, fun h hh a ha => ?_, fun w hw q hq n hn => key w (.inr hw) q hq n hn
    (domain_restrict_of_play hw hn)⟩
  · obtain ⟨q, hq⟩ := exists_run hc hX ht hp₀ (.inl (empty_mem_finSeq _) : FinInf (∅ : M))
    rw [hPv _ (empty_mem_finSeq _) q hq, domain_empty, ← zero_def, hq.2.1]
  · obtain ⟨hd, hh'⟩ := fs_dom hh
    obtain ⟨hah, had⟩ := append_fs hh ha
    obtain ⟨q, hq⟩ := exists_run hc hX ht hp₀ (.inl hah : FinInf (append h a))
    have hr : (append h a) ↾ (domain h) = h := append_restrict hh' ha
    have h₁ := key _ (.inl hah) q hq _ hd (by rw [hr])
    rw [hr] at h₁
    have h₂ : (append h a) ↾ (succ (domain h)) = append h a := by
      rw [← had]
      have := IsFunction.of_mem (fs_dom hah).2
      exact IsFunction.restrict_eq_self _ _ (subset_refl _)
    rw [hPv _ hah q hq, had, hq.2.2 _ hd, round, h₁, h₂, append_value hh' ha]

end pos

/-- A finite sequence has extensions of any given length. -/
lemma exists_long {Y p n : M} (hY : ∃ y, y ∈ Y) (hp : p ∈ finSeq Y) (hn : n ∈ (ω : M)) :
    ∃ q ∈ finSeq Y, p ⊆ q ∧ n ⊆ domain q := by
  obtain ⟨r, hr, hpr⟩ := exists_above hY hp
  obtain ⟨hd, hp'⟩ := fs_dom hp
  have := IsOrdinal.nat hd; have := IsOrdinal.nat hn
  rcases IsOrdinal.mem_trichotomy (α := n) (β := domain p) with h | h | h
  · exact ⟨p, hp, subset_refl _, IsOrdinal.toIsTransitive.transitive _ h⟩
  · exact ⟨p, hp, subset_refl _, h ▸ subset_refl _⟩
  · have hdr := domain_restrict_of_play hr hn
    have hrf := IsFunction.of_mem hr
    refine ⟨r ↾ n, restrict_mem_finSeq hr hn, ?_, hdr.symm ▸ subset_refl _⟩
    exact sub_of_dom hrf hpr (restrict_subset _ _) (IsFunction.of_mem hp')
      (hdr.symm ▸ IsOrdinal.toIsTransitive.transitive _ h)

/-- A responder who always reaches `B` from the position `p₀` shows that `B` is comeager above `p₀`.
-/
theorem com_of_responder {Y c X t p₀ B : M} (hY : IsAlphabet Y) (hc : c ∈ (ω : M) ^ finSeq (ω : M))
    (hci : ∀ s ∈ finSeq (ω : M), ∀ t ∈ finSeq (ω : M), c ‘ s = c ‘ t → s = t) (hX : IsExt Y X)
    (ht : t ∈ (ω : M) ^ (ω : M)) (hp₀ : p₀ ∈ finSeq Y)
    (H : ∀ w ∈ (ω : M) ^ (ω : M), ∀ q, IsRun Y c X t p₀ w q → ∀ r ∈ Y ^ (ω : M),
      (∀ n ∈ (ω : M), q ‘ n ⊆ r) → r ∈ B) : ComOn Y p₀ B := by
  obtain ⟨P, hP, hP0, hPs, hPq⟩ := exists_pos hc hX ht hp₀
  obtain ⟨D, hD⟩ := separation_exists ((ω : M) ×ˢ finSeq Y) (fun x => ∀ h ∈ finSeq (ω : M),
    c ‘ h = kpair.π₁ x → domain (P ‘ h) ⊆ domain (kpair.π₂ x) ∧ (P ‘ h ⊆ kpair.π₂ x →
      ∃ a ∈ (ω : M), P ‘ (append h a) ⊆ kpair.π₂ x)) (by clear * -; definability)
  refine ⟨D, fun m hm p hp hpp => ?_, fun r hr hpr hrD => ?_⟩
  · by_cases hex : ∃ h ∈ finSeq (ω : M), c ‘ h = m
    · obtain ⟨h, hh, rfl⟩ := hex
      have hPh := value_mem hP hh
      obtain ⟨q, hq, hpq, hdq⟩ := exists_long hY.nonempty hp (fs_dom hPh).1
      by_cases hsub : P ‘ h ⊆ q
      · obtain ⟨a, ha, haq⟩ := hX.all _ hPh q hq hsub
        have hah := (append_fs hh ha).1
        have h₁ := hX.lt _ (value_mem hX.fn (kpair_mem_iff.2 ⟨hPh, ha⟩)) _
          (value_mem ht (value_mem hc hah))
        rw [← hPs h hh a ha] at h₁
        have h₂ : q ⊆ P ‘ (append h a) := subset_trans haq h₁.1
        refine ⟨_, value_mem hP hah, subset_trans hpq h₂, (hD _).2 ⟨kpair_mem_iff.2
          ⟨value_mem hc hh, value_mem hP hah⟩, fun h' hh' he => ?_⟩⟩
        obtain rfl := hci h' hh' h hh (by simpa using he)
        simp only [kpair.π₂_kpair]
        exact ⟨subset_trans hdq (domain_mono h₂), fun _ => ⟨a, ha, subset_refl _⟩⟩
      · refine ⟨q, hq, hpq, (hD _).2 ⟨kpair_mem_iff.2 ⟨value_mem hc hh, hq⟩, fun h' hh' he => ?_⟩⟩
        obtain rfl := hci h' hh' h hh (by simpa using he)
        simp only [kpair.π₂_kpair]
        exact ⟨hdq, fun h => absurd h hsub⟩
    · exact ⟨p, hp, subset_refl _, (hD _).2 ⟨kpair_mem_iff.2 ⟨hm, hp⟩, fun h hh he =>
        absurd ⟨h, hh, by simpa using he⟩ hex⟩⟩
  · have hrf := IsFunction.of_mem hr
    have hst : ∀ h ∈ finSeq (ω : M), ∃ a ∈ (ω : M), P ‘ h ⊆ r → P ‘ (append h a) ⊆ r := by
      intro h hh
      obtain ⟨d, hd, hdr, hdD⟩ := hrD _ (value_mem hc hh)
      obtain ⟨h₁, h₂⟩ := ((hD _).1 hdD).2 h hh (by simp)
      simp only [kpair.π₂_kpair] at h₁ h₂
      by_cases hsub : P ‘ h ⊆ r
      · obtain ⟨a, ha, had⟩ := h₂ (sub_of_dom hrf hsub hdr
          (IsFunction.of_mem (fs_dom (value_mem hP hh)).2) h₁)
        exact ⟨a, ha, fun _ => subset_trans had hdr⟩
      · exact ⟨0, zero_mem_ω, fun h => absurd h hsub⟩
    have hid := identity_mem_function (ω : M)
    have hidv : ∀ n ∈ (ω : M), (identity (ω : M)) ‘ n = n := fun n hn => value_eq hid (by simp [hn])
    obtain ⟨G, hG, hGs⟩ := exists_select (X := finSeq (ω : M)) (A := (ω : M)) hid
      (fun s hs t ht h => by rwa [hidv s hs, hidv t ht] at h)
      (fun h a => P ‘ h ⊆ r → P ‘ (append h a) ⊆ r) (by clear * -; definability) hst
    obtain ⟨w, hw, hwG⟩ := exists_play_following hG
    obtain ⟨q, hq⟩ := exists_run hc hX ht hp₀ (.inr hw : FinInf w)
    have key : ∀ n ∈ (ω : M), P ‘ (w ↾ n) ⊆ r := by
      apply naturalNumber_induction
      · clear * -; definability
      · rw [zero_def, restrict_empty_eq, hP0]; exact hpr
      · intro n hn ih
        obtain ⟨hf, hwn⟩ := hwG n hn
        have h₁ := hGs _ hf ih
        rw [← hwn] at h₁
        have h₂ := restrict_mem_function hw (ω_succ_closed hn)
        have := append_eq h₂
        rw [restrict_restrict_of_subset (by simp), value_restrict hw (ω_succ_closed hn)
            (mem_succ_self n)]
          at this
        rwa [← this]
    exact H w hw q hq r hr fun n hn => by rw [hPq w hw q hq n hn]; exact key n hn

/-! ### The Banach–Mazur game -/

/-- `q` is the sequence of positions in the run with moves `x` and `y`. -/
def IsBM (Y X x y q : M) : Prop := q ∈ finSeq Y ^ (ω : M) ∧ q ‘ 0 = ∅ ∧
  ∀ n ∈ (ω : M), q ‘ (succ n) = X ‘ ⟨X ‘ ⟨q ‘ n, x ‘ n⟩ₖ, y ‘ n⟩ₖ

/-- Player I wins if the sequence produced lies outside `A`. -/
def BMWin (Y X A x y : M) : Prop := ∀ q, IsBM Y X x y q → ∀ r ∈ Y ^ (ω : M),
  (∀ n ∈ (ω : M), q ‘ n ⊆ r) → r ∉ A

lemma bmWin_definable (Y X A : M) : ℒₛₑₜ-relation (BMWin Y X A) := by
  unfold BMWin IsBM; definability

/-- **The property of Baire under `AD`.** -/
theorem AD.comOn_or (hM : M ⊨ ZF) (hAD : AD M) {Y : M} (hY : IsAlphabet Y) (A : M) :
    ComOn Y ∅ A ∨ ∃ p ∈ finSeq Y, ComOn Y p ((Y ^ (ω : M)) \ A) := by
  obtain ⟨c, hc, hci⟩ := exists_injection (M := M)
  obtain ⟨X, hX⟩ := exists_isExt hY
  have h0 := empty_mem_finSeq Y
  rcases hAD.functional hM hc hci (BMWin Y X A) (bmWin_definable Y X A) with ⟨s, hs, hw⟩
      | ⟨t, ht, hw⟩
  · -- a strategy of player I, from the position after the first move
    right
    have h₁ := value_mem hs (value_mem hc (empty_mem_finSeq (ω : M)))
    have hp₀ := value_mem hX.fn (kpair_mem_iff.2 ⟨h0, h₁⟩)
    refine ⟨_, hp₀, com_of_responder hY hc hci hX hs hp₀ fun w hwω q hq r hr hqr => ?_⟩
    obtain ⟨hx, hwin⟩ := hw w hwω
    -- the sequence of positions at which player I is to move
    obtain ⟨q', hq', hq0, hqs⟩ := exists_natRec (X := finSeq Y) (a := ∅)
      (fun n z => X ‘ ⟨X ‘ ⟨z, (LI c s w) ‘ n⟩ₖ, w ‘ n⟩ₖ) (by clear * -; definability) h0
      fun n hn z hz => value_mem hX.fn (kpair_mem_iff.2 ⟨value_mem hX.fn
        (kpair_mem_iff.2 ⟨hz, value_mem hx hn⟩), value_mem hwω hn⟩)
    have key : ∀ n ∈ (ω : M), X ‘ ⟨q' ‘ n, (LI c s w) ‘ n⟩ₖ = q ‘ n := by
      apply naturalNumber_induction
      · clear * -; definability
      · rw [hq0, hq.2.1, LI_digit hx zero_mem_ω, zero_def, restrict_empty_eq]
      · intro n hn ih
        rw [hqs n hn, ih, hq.2.2 n hn, round, LI_digit hx (ω_succ_closed hn)]
    have := hwin q' ⟨hq', hq0, hqs⟩ r hr fun n hn => subset_trans
      (hX.lt _ (value_mem hq' hn) _ (value_mem hx hn)).1 (key n hn ▸ hqr n hn)
    exact mem_sdiff_iff.2 ⟨hr, this⟩
  · left
    refine com_of_responder hY hc hci hX ht h0 fun w hwω q hq r hr hqr => ?_
    obtain ⟨hy, hwin⟩ := hw w hwω
    simp only [BMWin, not_forall, not_not] at hwin
    obtain ⟨q', hq', r', hr', hqr', hA⟩ := hwin
    -- the two sequences of positions are equal, and so are the reals
    have hqq : ∀ n ∈ (ω : M), q' ‘ n = q ‘ n := by
      apply naturalNumber_induction
      · clear * -; definability
      · rw [hq'.2.1, hq.2.1]
      · intro n hn ih; rw [hq'.2.2 n hn, hq.2.2 n hn, ih, round, LII_digit hy hn]
    have hlen : ∀ n ∈ (ω : M), n ⊆ domain (q ‘ n) := by
      apply naturalNumber_induction
      · clear * -; definability
      · simp [zero_def]
      · intro n hn ih k hk
        have h₁ := (round_mem hc hX ht (.inr hwω : FinInf w) hn (value_mem hq.1 hn))
        rw [← hq.2.2 n hn] at h₁
        have h₂ := IsOrdinal.nat (fs_dom h₁.1).1
        have h₃ := IsOrdinal.nat (fs_dom (value_mem hq.1 hn)).1
        have h₄ := IsOrdinal.nat hn
        have : ∀ x y : M, x = y → y ∈ domain (q ‘ (succ n)) → x ∈ domain (q ‘ (succ n)) := by
          rintro _ _ rfl h; exact h
        have : n ∈ domain (q ‘ (succ n)) := by
          rcases IsOrdinal.subset_iff.1 ih with h | h
          exacts [this _ _ h h₁.2.2, h₂.transitive _ h₁.2.2 _ h]
        rcases mem_succ_iff.1 hk with rfl | hk
        exacts [this, h₂.transitive _ this _ hk]
    have : r' = r := play_ext hr' hr fun k hk => by
      have hk' := hlen _ (ω_succ_closed hk) k (mem_succ_self k)
      obtain ⟨y, hy⟩ := mem_domain_iff.1 hk'
      rw [value_eq hr (hqr _ (ω_succ_closed hk) _ hy),
        value_eq hr' (hqr' _ (ω_succ_closed hk) _ (hqq _ (ω_succ_closed hk) ▸ hy))]
    exact this ▸ hA

/-- The property of Baire for sets of reals. -/
theorem AD.com_or (hM : M ⊨ ZF) (hAD : AD M) (A : M) :
    Com ∅ A ∨ ∃ p ∈ finSeq (ω : M), Com p (((ω : M) ^ (ω : M)) \ A) :=
  hAD.comOn_or hM isAlphabet_omega A

end ADPlus
