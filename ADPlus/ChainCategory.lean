import ADPlus.Contractions

/-!
# A set with an invariant contraction is not reducible to its complement

The result is `AD.not_wle_compl`. The proof uses category for infinite
compositions of functions. -/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A dense set of finite sequences gives a comeager set. -/
lemma Com.of_dense {p B O : M}
    (h : ∀ q ∈ finSeq (ω : M), p ⊆ q → ∃ d ∈ finSeq (ω : M), q ⊆ d ∧ d ∈ O)
    (hB : ∀ r ∈ (ω : M) ^ (ω : M), ∀ d ∈ finSeq (ω : M), d ⊆ r → d ∈ O → r ∈ B) : Com p B := by
  obtain ⟨D, hD⟩ := separation_exists ((ω : M) ×ˢ finSeq (ω : M)) (fun x => kpair.π₂ x ∈ O)
    (by clear * -; definability)
  have hD' : ∀ n d, ⟨n, d⟩ₖ ∈ D ↔ (n ∈ (ω : M) ∧ d ∈ finSeq (ω : M)) ∧ d ∈ O := fun n d => by
    rw [hD, kpair_mem_iff]; simp
  refine ⟨D, fun n hn q hq hpq => ?_, fun r hr _ hrD => ?_⟩
  · obtain ⟨d, hd, hqd, hdO⟩ := h q hq hpq
    exact ⟨d, hd, hqd, (hD' _ _).2 ⟨⟨hn, hd⟩, hdO⟩⟩
  · obtain ⟨d, hd, hdr, hdD⟩ := hrD 0 zero_mem_ω
    exact hB r hr d hd hdr ((hD' _ _).1 hdD).2

lemma max_ω {a b : M} (ha : a ∈ (ω : M)) (hb : b ∈ (ω : M)) : ∃ k ∈ (ω : M), a ⊆ k ∧ b ⊆ k := by
  have := IsOrdinal.nat ha; have := IsOrdinal.nat hb
  rcases IsOrdinal.mem_trichotomy (α := a) (β := b) with h | h | h
  · exact ⟨b, hb, IsOrdinal.toIsTransitive.transitive _ h, subset_refl _⟩
  · exact ⟨a, ha, subset_refl _, h ▸ subset_refl _⟩
  · exact ⟨a, ha, subset_refl _, IsOrdinal.toIsTransitive.transitive _ h⟩

/-- A family of continuous functions; the one with the letter `0` is a contraction. -/
structure IsLetters (G : M) : Prop where
  fn : G ∈ (((ω : M) ^ (ω : M)) ^ ((ω : M) ^ (ω : M))) ^ (ω : M)
  cont : ∀ a ∈ (ω : M), Cont (G ‘ a)
  contr : ∀ x ∈ (ω : M) ^ (ω : M), ∀ y ∈ (ω : M) ^ (ω : M), ∀ k ∈ (ω : M), x ↾ k = y ↾ k →
    ((G ‘ 0) ‘ x) ↾ (succ k) = ((G ‘ 0) ‘ y) ↾ (succ k)

/-- `Y` is a chain along `p` below `K`. -/
def ChainBelow (G p K Y : M) : Prop := Y ∈ ((ω : M) ^ (ω : M)) ^ (ω : M) ∧
  ∀ n ∈ K, Y ‘ n = (G ‘ (p ‘ n)) ‘ (Y ‘ (succ n))

instance ChainBelow.definable : ℒₛₑₜ-relation₄[M] ChainBelow := by unfold ChainBelow; definability

section chains
variable {G : M} (hG : IsLetters G)
include hG

lemma IsLetters.app {a x : M} (ha : a ∈ (ω : M)) (hx : x ∈ (ω : M) ^ (ω : M)) :
    (G ‘ a) ‘ x ∈ (ω : M) ^ (ω : M) := value_mem (value_mem hG.fn ha) hx

omit hG in
lemma ChainBelow.mono {p K K' Y : M} (h : ChainBelow G p K Y) (hK : K' ⊆ K) : ChainBelow G p K' Y :=
  ⟨h.1, fun n hn => h.2 n (hK n hn)⟩

/-- A finite chain with a given last value exists. -/
lemma IsLetters.exists_below {p : M} (hp : p ∈ (ω : M) ^ (ω : M)) : ∀ K ∈ (ω : M),
    ∀ y ∈ (ω : M) ^ (ω : M), ∃ Y, ChainBelow G p K Y ∧ Y ‘ K = y := by
  classical
  apply naturalNumber_induction
  · clear * -; definability
  · intro y hy
    obtain ⟨Y, hY, hYr⟩ := exists_graph (X := (ω : M)) (Y := (ω : M) ^ (ω : M)) (fun _ => y)
      (by definability) fun _ _ => hy
    exact ⟨Y, ⟨hY, fun n hn => absurd hn (by simp [zero_def])⟩,
      value_eq hY ((hYr _ _).2 ⟨zero_mem_ω, rfl⟩)⟩
  · intro K hK ih y hy
    obtain ⟨Z, hZ, hZK⟩ := ih _ (hG.app (value_mem hp hK) hy)
    obtain ⟨Y, hY, hYr⟩ := exists_graph (X := (ω : M)) (Y := (ω : M) ^ (ω : M))
      (fun n => if n = succ K then y else Z ‘ n) (by
        change ℒₛₑₜ-relation (fun z n : M => z = if n = succ K then y else Z ‘ n)
        simp only [eq_ite_iff]; clear * -; definability) fun n hn => by
        split_ifs; exacts [hy, value_mem hZ.1 hn]
    have hv : ∀ n ∈ (ω : M), Y ‘ n = if n = succ K then y else Z ‘ n := fun n hn =>
      value_eq hY ((hYr _ _).2 ⟨hn, rfl⟩)
    have hKω := ω_succ_closed hK
    refine ⟨Y, ⟨hY, fun n hn => ?_⟩, by rw [hv _ hKω]; simp⟩
    have hnω := subset_omega_of_mem _ hKω n hn
    have hne : n ≠ succ K := fun h => mem_irrefl _ (h ▸ hn)
    rw [hv n hnω, hv _ (ω_succ_closed hnω), ite_eq_right hne]
    rcases mem_succ_iff.1 hn with rfl | hn
    · simp [hZK]
    · have : succ n ≠ succ K := fun h => mem_irrefl n (succ_inj.1 h ▸ hn)
      rw [ite_eq_right this]; exact hZ.2 n hn

/-- **Continuity of finite compositions**: near a finite chain `Z`, the `i`th value depends only on
finitely many digits of the last one. -/
lemma IsLetters.below_cont {p N Z : M} (hp : p ∈ (ω : M) ^ (ω : M)) (hN : N ∈ (ω : M))
    (hZ : ChainBelow G p N Z) : ∀ i ∈ (ω : M), i ⊆ N → ∀ m ∈ (ω : M), ∃ k ∈ (ω : M),
      ∀ Y, ChainBelow G p N Y → (Y ‘ N) ↾ k = (Z ‘ N) ↾ k → (Y ‘ i) ↾ m = (Z ‘ i) ↾ m := by
  let P : M → Prop := fun i => ∀ m ∈ (ω : M), ∃ k ∈ (ω : M),
    ∀ Y, ChainBelow G p N Y → (Y ‘ N) ↾ k = (Z ‘ N) ↾ k → (Y ‘ i) ↾ m = (Z ‘ i) ↾ m
  have hP : ℒₛₑₜ-predicate P := by unfold P; clear * -; definability
  have hstep : ∀ n ∈ N, P (succ n) → P n := fun n hn h m hm => by
    have hnω := subset_omega_of_mem N hN n hn
    have hsn := ω_succ_closed hnω
    obtain ⟨l, hl, hl'⟩ :=
      (hG.cont _ (value_mem hp hnω)).finite (value_mem hG.fn (value_mem hp hnω))
      (value_mem hZ.1 hsn) m hm
    obtain ⟨k, hk, hk'⟩ := h l hl
    exact ⟨k, hk, fun Y hY hYk => by
      rw [hY.2 n hn, hZ.2 n hn]; exact hl' _ (value_mem hY.1 hsn) (hk' Y hY hYk)⟩
  have hdown : ∀ n ∈ (ω : M), n ⊆ N → P n → ∀ i ∈ (ω : M), i ⊆ n → P i := by
    apply naturalNumber_induction
    · clear * - hP; definability
    · intro _ h i _ hi
      obtain rfl : i = 0 := subset_antisymm hi (by simp [zero_def])
      exact h
    · intro n hn ih hnN h i hi hin
      have hnN' : n ∈ N := hnN n (mem_succ_self n)
      have := IsOrdinal.nat hi; have := IsOrdinal.nat (ω_succ_closed hn); have := IsOrdinal.nat hn
      rcases IsOrdinal.subset_iff.1 hin with rfl | h'
      · exact h
      · refine ih (subset_trans (by simp) hnN) (hstep n hnN' h) i hi ?_
        rcases mem_succ_iff.1 h' with rfl | h'
        exacts [subset_refl _, IsOrdinal.toIsTransitive.transitive _ h']
  exact fun i hi hiN => hdown N hN (subset_refl _) (fun m hm => ⟨m, hm, fun _ _ h => h⟩) i hi hiN

/-- After a long stretch of the letter `0` the value is close to the fixed point `x₀`. -/
lemma IsLetters.stretch {p N x₀ : M}
    (h0 : ∀ n ∈ (ω : M), N ⊆ n → p ‘ n = 0) (hx₀ : x₀ ∈ (ω : M) ^ (ω : M))
        (hfix : (G ‘ 0) ‘ x₀ = x₀) :
    ∀ l ∈ (ω : M), ∀ n ∈ (ω : M), N ⊆ n → ∃ K ∈ (ω : M), ∀ Y, ChainBelow G p K Y →
      (Y ‘ n) ↾ l = x₀ ↾ l := by
  apply naturalNumber_induction
  · clear * -; definability
  · intro n _ _; exact ⟨0, zero_mem_ω, fun Y _ => by simp [zero_def]⟩
  · intro l hl ih n hn hNn
    obtain ⟨K, hK, h⟩ := ih _ (ω_succ_closed hn) (subset_trans hNn (by simp))
    obtain ⟨K', hK', h₁, h₂⟩ := max_ω hK (ω_succ_closed hn)
    refine ⟨K', hK', fun Y hY => ?_⟩
    rw [hY.2 n (h₂ n (mem_succ_self n)), h0 n hn hNn, ← congrArg (fun z => z ↾ (succ l)) hfix]
    exact hG.contr _ (value_mem hY.1 (ω_succ_closed hn)) _ hx₀ l hl (h Y (hY.mono h₁))

/-- `Y` is the only chain along `r`. -/
def UniqueChain (G r Y : M) : Prop := ChainBelow G r ω Y ∧ ∀ Y', ChainBelow G r ω Y' → Y' = Y

omit hG in
instance UniqueChain.definable : ℒₛₑₜ-relation₃[M] UniqueChain := by
  unfold UniqueChain; definability

omit hG in
lemma chainBelow_congr {p r K Y : M} (h : ∀ n ∈ K, p ‘ n = r ‘ n) :
    ChainBelow G p K Y ↔ ChainBelow G r K Y :=
  and_congr_right fun _ => forall₂_congr fun n hn => by rw [h n hn]

/-- The first `m` digits of the `i`th value are the same for all chains along `r` below `K`. -/
def ChainDecides (G r i m K : M) : Prop := ∀ Y Y', ChainBelow G r K Y → ChainBelow G r K Y' →
  (Y ‘ i) ↾ m = (Y' ‘ i) ↾ m

omit hG in
lemma chainDecides_definable (G : M) : ℒₛₑₜ-relation₄ (ChainDecides G) :=
    by unfold ChainDecides; definability

/-- Density. -/
lemma IsLetters.dense {x₀ : M} (hx₀ : x₀ ∈ (ω : M) ^ (ω : M)) (hfix : (G ‘ 0) ‘ x₀ = x₀) {i m q : M}
    (hi : i ∈ (ω : M)) (hm : m ∈ (ω : M)) (hq : q ∈ finSeq (ω : M)) :
    ∃ d ∈ finSeq (ω : M), q ⊆ d ∧ ChainDecides G d i m (domain d) := by
  obtain ⟨q', hq', hqq', hiq'⟩ := exists_long ⟨0, zero_mem_ω⟩ hq hi
  obtain ⟨hN, hq''⟩ := fs_dom hq'
  -- the extension of `q'` by zeros
  obtain ⟨r, hr, hrv⟩ : ∃ r ∈ (ω : M) ^ (ω : M), ∀ n ∈ (ω : M), r ‘ n = q' ‘ n := by
    obtain ⟨r, hr, hrr⟩ := exists_graph (X := (ω : M)) (Y := (ω : M)) (fun n => q' ‘ n)
      (by clear * -; definability) fun n _ => value_fs_mem hq'
    exact ⟨r, hr, fun n hn => value_eq hr ((hrr _ _).2 ⟨hn, rfl⟩)⟩
  have hNo := IsOrdinal.nat hN
  have hr0 : ∀ n ∈ (ω : M), domain q' ⊆ n → r ‘ n = 0 := fun n hn h => by
    rw [hrv n hn, zero_def]; ext z
    simp only [value, mem_sep_iff, not_mem_empty, iff_false]
    rintro ⟨-, y, -, hy⟩; exact mem_irrefl n (h n (mem_domain_of_kpair_mem hy))
  have hq'r : q' ⊆ r := by
    refine (subset_iff_restrict hq'' hr hN).2 (seq_ext (restrict_mem_function hr hN)
        hq'' fun k hk => ?_)
    rw [value_restrict hr hN hk, hrv k (subset_omega_of_mem _ hN k hk)]
  obtain ⟨Z, hZ, hZN⟩ := hG.exists_below hr _ hN x₀ hx₀
  obtain ⟨k, hk, hkc⟩ := hG.below_cont hr hN hZ i hi hiq' m hm
  obtain ⟨K, hK, hKs⟩ := hG.stretch hr0 hx₀ hfix k hk _ hN (subset_refl _)
  obtain ⟨K', hK', h₁, h₂⟩ := max_ω hK hN
  have hd := domain_restrict_of_play hr hK'
  refine ⟨r ↾ K', restrict_mem_finSeq hr hK', subset_trans hqq' (sub_of_dom (IsFunction.of_mem hr)
    hq'r (restrict_subset _ _) (IsFunction.of_mem hq'') (hd.symm ▸ h₂)), ?_⟩
  rw [hd]
  have key : ∀ Y, ChainBelow G (r ↾ K') K' Y → (Y ‘ i) ↾ m = (Z ‘ i) ↾ m := fun Y hY => by
    have hY := (chainBelow_congr fun n hn => value_restrict hr hK' hn).1 hY
    exact hkc Y (hY.mono h₂) (by rw [hKs Y (hY.mono h₁), hZN])
  exact fun Y Y' hY hY' => (key Y hY).trans (key Y' hY').symm

/-- If all digits are decided along `r`, there is exactly one chain along `r`. -/
lemma IsLetters.exists_uniqueChain {r : M} (hr : r ∈ (ω : M) ^ (ω : M))
    (h : ∀ i ∈ (ω : M), ∀ m ∈ (ω : M), ∃ K ∈ (ω : M), ChainDecides G r i m K) : ∃ Y,
        UniqueChain G r Y := by
  have hid := identity_mem_function (ω : M)
  -- `V i m v`: the digit `m` of the `i`th value is decided to be `v`
  let V : M → M → M → Prop := fun i m v => ∃ K ∈ (ω : M), ∀ Z, ChainBelow G r K Z → (Z ‘ i) ‘ m = v
  have hVd : ℒₛₑₜ-relation₃ V := by unfold V; clear * -; definability
  have hVu : ∀ i m v v', V i m v → V i m v' → v = v' := by
    rintro i m v v' ⟨K, hK, h₁⟩ ⟨K', hK', h₂⟩
    obtain ⟨L, hL, h₃, h₄⟩ := max_ω hK hK'
    obtain ⟨Z, hZ, -⟩ := hG.exists_below hr L hL _ hid
    rw [← h₁ Z (hZ.mono h₃), ← h₂ Z (hZ.mono h₄)]
  have hVe : ∀ i ∈ (ω : M), ∀ m ∈ (ω : M), ∃ v ∈ (ω : M), V i m v := fun i hi m hm => by
    obtain ⟨K, hK, h'⟩ := h i hi _ (ω_succ_closed hm)
    obtain ⟨Z, hZ, -⟩ := hG.exists_below hr K hK _ hid
    refine ⟨(Z ‘ i) ‘ m, value_mem (value_mem hZ.1 hi) hm, K, hK, fun Z' hZ' => ?_⟩
    exact (restrict_eq_iff (value_mem hZ.1 hi) (value_mem hZ'.1 hi) (ω_succ_closed hm)).1
      (h' _ _ hZ' hZ) m (mem_succ_self m)
  -- the chain
  obtain ⟨T, hT⟩ := separation_exists ((ω : M) ×ˢ ((ω : M) ^ (ω : M)))
    (fun x => ∀ m ∈ (ω : M), V (kpair.π₁ x) m ((kpair.π₂ x) ‘ m)) (by clear * - hVd; definability)
  have hT' : ∀ i y, ⟨i, y⟩ₖ ∈ T ↔ (i ∈ (ω : M) ∧ y ∈ (ω : M) ^ (ω : M)) ∧ ∀ m ∈ (ω : M),
      V i m (y ‘ m) :=
    fun i y => by rw [hT, kpair_mem_iff]; simp
  have hTf : T ∈ ((ω : M) ^ (ω : M)) ^ (ω : M) :=
    mem_function.intro (fun p hp => ((hT p).1 hp).1) fun i hi => by
      obtain ⟨y, hy⟩ := separation_exists ((ω : M) ×ˢ (ω : M))
          (fun x => V i (kpair.π₁ x) (kpair.π₂ x))
        (by clear * - hVd; definability)
      have hyf : y ∈ (ω : M) ^ (ω : M) := mem_function.intro (fun p hp => ((hy p).1 hp).1)
          fun m hm => by
        obtain ⟨v, hv, h'⟩ := hVe i hi m hm
        exact ⟨v, (hy _).2 ⟨kpair_mem_iff.2 ⟨hm, hv⟩, by simpa using h'⟩, fun v' h'' =>
          hVu i m _ _ (by simpa using ((hy _).1 h'').2) h'⟩
      refine ⟨y, (hT' _ _).2 ⟨⟨hi, hyf⟩, fun m hm => by
        simpa using ((hy _).1 (kpair_value_mem hyf hm)).2⟩, fun y' h' => ?_⟩
      obtain ⟨⟨-, hy'⟩, h''⟩ := (hT' _ _).1 h'
      exact play_ext hy' hyf fun m hm => hVu i m _ _ (h'' m hm)
        (by simpa using ((hy _).1 (kpair_value_mem hyf hm)).2)
  have hTv : ∀ i ∈ (ω : M), ∀ m ∈ (ω : M), V i m ((T ‘ i) ‘ m) := fun i hi =>
    ((hT' _ _).1 (kpair_value_mem hTf hi)).2
  -- finitely many digits at once
  have hTr : ∀ i ∈ (ω : M), ∀ m ∈ (ω : M), ∃ K ∈ (ω : M), ∀ Z, ChainBelow G r K Z →
      (Z ‘ i) ↾ m = (T ‘ i) ↾ m := fun i hi m hm => by
    obtain ⟨K, hK, h'⟩ := h i hi m hm
    refine ⟨K, hK, fun Z hZ => (restrict_eq_iff (value_mem hTf hi) (value_mem hZ.1 hi)
        hm).2 fun j hj => ?_⟩
    have hjω := subset_omega_of_mem m hm j hj
    refine hVu i j _ _ ⟨K, hK, fun Z' hZ' => ?_⟩ (hTv i hi j hjω)
    exact (restrict_eq_iff (value_mem hZ.1 hi) (value_mem hZ'.1 hi) hm).1 (h' _ _ hZ' hZ) j hj
  refine ⟨T, ⟨hTf, fun n hn => ?_⟩, fun Y hY => ?_⟩
  · have hsn := ω_succ_closed hn
    have hrn := value_mem hr hn
    refine play_ext (value_mem hTf hn) (hG.app hrn (value_mem hTf hsn)) fun m hm => ?_
    obtain ⟨k, hk, hkc⟩ := hG.cont _ hrn _ (value_mem hTf hsn) m hm
    obtain ⟨K₁, hK₁, h₁⟩ := hTr _ hsn k hk
    refine hVu n m _ _ (hTv n hn m hm) ?_
    obtain ⟨K, hK, h₂, h₃⟩ := max_ω hK₁ hsn
    exact ⟨K, hK, fun Z hZ => by
      rw [hZ.2 n (h₃ n (mem_succ_self n))]
      exact hkc _ (value_mem hZ.1 hsn) (h₁ Z (hZ.mono h₂))⟩
  · refine play_ext hY.1 hTf fun i hi => play_ext (value_mem hY.1 hi) (value_mem hTf hi)
      fun m hm => ?_
    obtain ⟨K, hK, h'⟩ := hTv i hi m hm
    exact h' Y (hY.mono (subset_omega_of_mem K hK))

/-- **Along a comeager set of `r` there is exactly one chain.** -/
theorem IsLetters.com_uniqueChain (hDC : DCReal M) {x₀ C : M} (hx₀ : x₀ ∈ (ω : M) ^ (ω : M))
    (hfix : (G ‘ 0) ‘ x₀ = x₀) (hC : ∀ r ∈ (ω : M) ^ (ω : M), (∃ Y, UniqueChain G r Y) → r ∈ C) :
    Com ∅ C := by
  have hd := chainDecides_definable G
  let B : M → M → M := fun i m => {r ∈ (ω : M) ^ (ω : M) ; ∃ K ∈ (ω : M), ChainDecides G r i m K}
  have hB : ∀ i m r, r ∈ B i m ↔ r ∈ (ω : M) ^ (ω : M) ∧ ∃ K ∈ (ω : M), ChainDecides G r i m K :=
    fun i m r => by simp only [B, mem_sep_iff]
  have hBd : ℒₛₑₜ-function₂ B := by
    have : ℒₛₑₜ-relation₃ (fun b i m : M => ∀ r, r ∈ b ↔ r ∈ (ω : M) ^ (ω : M) ∧
        ∃ K ∈ (ω : M), ChainDecides G r i m K) := by clear * - hd; definability
    refine this.of_iff fun v => ?_
    simp only [mem_ext_iff (x := v 0), hB]
    exact Iff.rfl
  let B' : M → M := fun i => {r ∈ (ω : M) ^ (ω : M) ; ∀ m ∈ (ω : M), ∃ K ∈ (ω : M),
      ChainDecides G r i m K}
  have hB' : ∀ i r, r ∈ B' i ↔ r ∈ (ω : M) ^ (ω : M) ∧ ∀ m ∈ (ω : M), ∃ K ∈ (ω : M),
      ChainDecides G r i m K := fun i r => by simp only [B', mem_sep_iff]
  have hBd' : ℒₛₑₜ-function₁ B' := by
    have : ℒₛₑₜ-relation (fun b i : M => ∀ r, r ∈ b ↔ r ∈ (ω : M) ^ (ω : M) ∧
        ∀ m ∈ (ω : M), ∃ K ∈ (ω : M), ChainDecides G r i m K) := by clear * - hd; definability
    refine this.of_iff fun v => ?_
    simp only [mem_ext_iff (x := v 0), hB']
    exact Iff.rfl
  clear_value B B'
  refine Com.inter hDC B' hBd' (fun i hi => ?_) fun r hr h =>
    hC r hr (hG.exists_uniqueChain hr fun i hi => ((hB' i r).1 (h i hi)).2)
  refine Com.inter hDC (B i) (by clear * - hBd; definability) (fun m hm => ?_) fun r hr h =>
    (hB' i r).2 ⟨hr, fun m hm => ((hB i m r).1 (h m hm)).2⟩
  obtain ⟨O, hO⟩ := separation_exists (finSeq (ω : M)) (fun d => ChainDecides G d i m (domain d))
    (by clear * - hd; definability)
  refine Com.of_dense (O := O) (fun q hq _ => ?_) fun r hr d hd hdr hdO => (hB i m r).2 ⟨hr, _,
    (fs_dom hd).1, ?_⟩
  · obtain ⟨d, hd, h₁, h₂⟩ := hG.dense hx₀ hfix hi hm hq
    exact ⟨d, hd, h₁, (hO d).2 ⟨hd, h₂⟩⟩
  · have h' := ((hO d).1 hdO).2
    have hv : ∀ n ∈ domain d, r ‘ n = d ‘ n := fun n hn =>
      value_eq hr (hdr _ (kpair_value_mem (fs_dom hd).2 hn))
    exact fun Y Y' hY hY' => h' Y Y' ((chainBelow_congr hv).1 hY) ((chainBelow_congr hv).1 hY')

/-- Prefixing a letter. -/
lemma UniqueChain.cons {a r Y : M} (ha : a ∈ (ω : M)) (hr : r ∈ (ω : M) ^ (ω : M))
    (h : UniqueChain G r Y) : ∃ Y', UniqueChain G (ADPlus.cons a r) Y' ∧
      Y' ‘ 0 = (G ‘ a) ‘ (Y ‘ 0) := by
  classical
  obtain ⟨hcr, hc0, hcs⟩ := cons_real ha hr
  have hY0 := hG.app ha (value_mem h.1.1 zero_mem_ω)
  obtain ⟨Z, hZ, hZr⟩ := exists_graph (X := (ω : M)) (Y := (ω : M) ^ (ω : M))
    (fun n => if n = 0 then (G ‘ a) ‘ (Y ‘ 0) else Y ‘ (⋃ˢ n)) (by
      change ℒₛₑₜ-relation (fun z n : M => z = if n = 0 then (G ‘ a) ‘ (Y ‘ 0) else Y ‘ (⋃ˢ n))
      simp only [eq_ite_iff]; clear * -; definability) fun n hn => by
      split_ifs with h0
      · exact hY0
      · obtain ⟨k, hk, rfl⟩ := (zero_or_succ n hn).resolve_left h0
        rw [sUnion_succ (IsOrdinal.nat hk)]; exact value_mem h.1.1 hk
  have hZ0 : Z ‘ 0 = (G ‘ a) ‘ (Y ‘ 0) := value_eq hZ ((hZr _ _).2 ⟨zero_mem_ω, by simp⟩)
  have hZs : ∀ k ∈ (ω : M), Z ‘ (succ k) = Y ‘ k := fun k hk =>
    value_eq hZ ((hZr _ _).2 ⟨ω_succ_closed hk, by
      rw [ite_eq_right (succ_ne_zero k), sUnion_succ (IsOrdinal.nat hk)]⟩)
  refine ⟨Z, ⟨⟨hZ, fun n hn => ?_⟩, fun Y' hY' => ?_⟩, hZ0⟩
  · rcases zero_or_succ n hn with rfl | ⟨k, hk, rfl⟩
    · rw [hZ0, hc0, hZs 0 zero_mem_ω]
    · rw [hZs k hk, hZs _ (ω_succ_closed hk), hcs k hk]; exact h.1.2 k hk
  · -- the tail of `Y'` is a chain along `r`
    obtain ⟨T, hT, hTr⟩ := exists_graph (X := (ω : M)) (Y := (ω : M) ^ (ω : M))
      (fun n => Y' ‘ (succ n)) (by clear * -; definability) fun n hn =>
        value_mem hY'.1 (ω_succ_closed hn)
    have hTv : ∀ n ∈ (ω : M), T ‘ n = Y' ‘ (succ n) := fun n hn =>
      value_eq hT ((hTr _ _).2 ⟨hn, rfl⟩)
    have hTY : T = Y := h.2 T ⟨hT, fun n hn => by
      rw [hTv n hn, hTv _ (ω_succ_closed hn), hY'.2 _ (ω_succ_closed hn), hcs n hn]⟩
    refine play_ext hY'.1 hZ fun n hn => ?_
    rcases zero_or_succ n hn with rfl | ⟨k, hk, rfl⟩
    · rw [hY'.2 0 zero_mem_ω, hc0, ← hTv 0 zero_mem_ω, hTY, hZ0]
    · rw [hZs k hk, ← hTv k hk, hTY]

end chains

/-- If a contraction preserves membership in `A`, then `A` is not reducible to its
complement. -/
theorem AD.not_wle_compl (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) {c s A : M}
    (hc : c ∈ (ω : M) ^ finSeq (ω : M)) (hs : s ∈ (ω : M) ^ (ω : M))
    (h₀ : ∀ x ∈ (ω : M) ^ (ω : M), (x ∈ A ↔ LI c s x ∈ A)) : ¬ WLE A (((ω : M) ^ (ω : M)) \ A) := by
  classical
  intro hle
  obtain ⟨g, hg, hgc, hgA⟩ := wadgeLE_iff.1 hle
  have hLd : ℒₛₑₜ-function₁ (LI c s) := by clear * -; definability
  have hLm : ∀ x ∈ (ω : M) ^ (ω : M), LI c s x ∈ (ω : M) ^ (ω : M) := fun x hx => LI_mem hc hs hx
  have hLa : ∀ x ∈ (ω : M) ^ (ω : M), ∀ y ∈ (ω : M) ^ (ω : M), ∀ k ∈ (ω : M), x ↾ k = y ↾ k →
      (LI c s x) ↾ (succ k) = (LI c s y) ↾ (succ k) := fun x hx y hy k hk h =>
    (restrict_eq_iff (hLm y hy) (hLm x hx) (ω_succ_closed hk)).2
      (LI_agree hx hy (hLm x hx) (hLm y hy) hk ((restrict_eq_iff hy hx hk).1 h))
  obtain ⟨f, hf, hfr⟩ := exists_graph (LI c s) hLd hLm
  have hfv : ∀ x ∈ (ω : M) ^ (ω : M), f ‘ x = LI c s x := fun x hx =>
    value_eq hf ((hfr _ _).2 ⟨hx, rfl⟩)
  -- the letter `1` is `g`, all other letters are `LI c s`
  obtain ⟨G, hG, hGr⟩ := exists_graph (X := (ω : M))
      (Y := ((ω : M) ^ (ω : M)) ^ ((ω : M) ^ (ω : M)))
    (fun a => if a = 1 then g else f) (by
      change ℒₛₑₜ-relation (fun z a : M => z = if a = 1 then g else f)
      simp only [eq_ite_iff]; clear * -; definability) fun a _ => by split_ifs; exacts [hg, hf]
  have hGv : ∀ a ∈ (ω : M), G ‘ a = if a = 1 then g else f := fun a ha =>
    value_eq hG ((hGr _ _).2 ⟨ha, rfl⟩)
  have hG0 : G ‘ 0 = f := by
    rw [hGv 0 zero_mem_ω]; exact ite_eq_right FFL.FirstOrder.SetTheory.one_ne_zero.symm
  have hfc : Cont f := fun p hp n hn => ⟨succ n, ω_succ_closed hn, fun q hq h => by
    rw [hfv q hq, hfv p hp]
    exact (restrict_eq_iff (hLm p hp) (hLm q hq) (ω_succ_closed (ω_succ_closed hn))).1
      (hLa q hq p hp _ (ω_succ_closed hn) h) n (mem_succ_iff.2 (.inr (mem_succ_self n)))⟩
  have hL : IsLetters G := ⟨hG, fun a ha => by rw [hGv a ha]; split_ifs; exacts [hgc, hfc],
    fun x hx y hy k hk h => by rw [hG0, hfv x hx, hfv y hy]; exact hLa x hx y hy k hk h⟩
  obtain ⟨x₀, hx₀, hfix⟩ := exists_fixed_real (LI c s) hLd hLm fun x hx y hy k hk h => by
    rw [LI_digit (hLm x hx) hk, LI_digit (hLm y hy) hk, h]
  -- the two colors
  obtain ⟨W₀, hW₀⟩ := separation_exists ((ω : M) ^ (ω : M))
      (fun r => ∃ Y, UniqueChain G r Y ∧ Y ‘ 0 ∈ A)
    (by clear * -; definability)
  obtain ⟨W₁, hW₁⟩ := separation_exists ((ω : M) ^ (ω : M))
      (fun r => ∃ Y, UniqueChain G r Y ∧ Y ‘ 0 ∉ A)
    (by clear * -; definability)
  have hstep : ∀ a ∈ (ω : M), ∀ r ∈ (ω : M) ^ (ω : M), ∀ Y, UniqueChain G r Y →
      ∃ Y', UniqueChain G (cons a r) Y' ∧ (Y' ‘ 0 ∈ A ↔ (a = 1 ∧ Y ‘ 0 ∉ A) ∨ (a ≠ 1 ∧ Y ‘ 0 ∈ A))
          := by
    intro a ha r hr Y hY
    obtain ⟨Y', hY', h0⟩ := hY.cons hL ha hr
    have hY0 := value_mem hY.1.1 (zero_mem_ω (V := M))
    refine ⟨Y', hY', ?_⟩
    rw [h0, hGv a ha]
    split_ifs with h1
    · have := hgA (Y ‘ 0)
      have hg0 := value_mem hg hY0
      simp only [mem_sdiff_iff, hY0, hg0, true_and] at this
      simp only [h1, true_and, ne_eq, not_true_eq_false, false_and, or_false]
      tauto
    · rw [hfv _ hY0, ← h₀ _ hY0]; simp [h1]
  have hcr := fun a (ha : a ∈ (ω : M)) r hr => (cons_real (r := r) ha hr).1
  refine coloring_core hDC (W₀ := W₀) (W₁ := W₁) (fun r _ h h' => ?_) (fun a ha => ?_)
    ⟨1, one_mem_ω, fun r hr => ⟨fun h => ?_, fun h => ?_⟩⟩ ?_
  · obtain ⟨-, Y, hY, h⟩ := (hW₀ r).1 h
    obtain ⟨-, Y', hY', h'⟩ := (hW₁ r).1 h'
    exact h' (hY'.2 Y hY.1 ▸ h)
  · by_cases h1 : a = 1
    · subst h1
      refine .inr fun r hr => ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨-, Y, hY, h⟩ := (hW₀ r).1 h
        obtain ⟨Y', hY', h'⟩ := hstep 1 ha r hr Y hY
        exact (hW₁ _).2 ⟨hcr 1 ha r hr, Y', hY', by rw [h']; simp [h]⟩
      · obtain ⟨-, Y, hY, h⟩ := (hW₁ r).1 h
        obtain ⟨Y', hY', h'⟩ := hstep 1 ha r hr Y hY
        exact (hW₀ _).2 ⟨hcr 1 ha r hr, Y', hY', by rw [h']; simp [h]⟩
    · refine .inl fun r hr => ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨-, Y, hY, h⟩ := (hW₀ r).1 h
        obtain ⟨Y', hY', h'⟩ := hstep a ha r hr Y hY
        exact (hW₀ _).2 ⟨hcr a ha r hr, Y', hY', by rw [h']; simp [h, h1]⟩
      · obtain ⟨-, Y, hY, h⟩ := (hW₁ r).1 h
        obtain ⟨Y', hY', h'⟩ := hstep a ha r hr Y hY
        exact (hW₁ _).2 ⟨hcr a ha r hr, Y', hY', by rw [h']; simp [h, h1]⟩
  · obtain ⟨-, Y, hY, h⟩ := (hW₀ r).1 h
    obtain ⟨Y', hY', h'⟩ := hstep 1 one_mem_ω r hr Y hY
    exact (hW₁ _).2 ⟨hcr 1 one_mem_ω r hr, Y', hY', by rw [h']; simp [h]⟩
  · obtain ⟨-, Y, hY, h⟩ := (hW₁ r).1 h
    obtain ⟨Y', hY', h'⟩ := hstep 1 one_mem_ω r hr Y hY
    exact (hW₀ _).2 ⟨hcr 1 one_mem_ω r hr, Y', hY', by rw [h']; simp [h]⟩
  · -- one of the colors is comeager somewhere
    have h0 := empty_mem_finSeq (ω : M)
    rcases hAD.com_or hM W₀ with h | ⟨p, hp, h⟩
    · exact ⟨∅, h0, .inl h⟩
    · refine ⟨p, hp, .inr ?_⟩
      obtain ⟨C, hC⟩ := separation_exists ((ω : M) ^ (ω : M)) (fun r => ∃ Y, UniqueChain G r Y)
        (by clear * -; definability)
      have hCc : Com p C := (hL.com_uniqueChain hDC hx₀ (by rw [hG0, hfv _ hx₀, hfix])
        fun r hr h => (hC r).2 ⟨hr, h⟩).mono_left (empty_subset _)
      refine Com.inter hDC (fun n => if n = 0 then C else ((ω : M) ^ (ω : M)) \ W₀) (by
        change ℒₛₑₜ-relation (fun y n : M => y = if n = 0 then C else ((ω : M) ^ (ω : M)) \ W₀)
        simp only [eq_ite_iff]; clear * -; definability) (fun n _ => by split_ifs; exacts [hCc, h])
        fun r hr h' => ?_
      have h₂ := h' 0 zero_mem_ω
      have h₃ := h' 1 one_mem_ω
      simp only [ite_true, FFL.FirstOrder.SetTheory.one_ne_zero, ite_false] at h₂ h₃
      obtain ⟨-, Y, hY⟩ := (hC r).1 h₂
      exact (hW₁ r).2 ⟨hr, Y, hY, fun hA => (mem_sdiff_iff.1 h₃).2 ((hW₀ r).2 ⟨hr, Y, hY, hA⟩)⟩

end ADPlus
