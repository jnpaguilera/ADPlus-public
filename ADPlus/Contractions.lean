import ADPlus.Coloring

/-!
# Contractions, and the coloring lemma for sets of reals

The main results are `AD.pair_reduce` (Larson, Lemma 4.1),
`AD.no_colored_contractions`, and wellfoundedness of the strategy order `SPrec`
(`AD.sPrec_wellfounded`). -/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- **Wadge's lemma for pairs of sets.** No disjointness is needed. -/
theorem AD.pair_reduce (hM : M ⊨ ZF) (hAD : AD M) {c : M} (hc : c ∈ (ω : M) ^ finSeq (ω : M))
    (hci : ∀ s ∈ finSeq (ω : M), ∀ t ∈ finSeq (ω : M), c ‘ s = c ‘ t → s = t) (A₀ A₁ B₀ B₁ : M) :
    (∃ s ∈ (ω : M) ^ (ω : M), ∀ w ∈ (ω : M) ^ (ω : M),
      (w ∈ B₀ → LI c s w ∈ A₀) ∧ (w ∈ B₁ → LI c s w ∈ A₁)) ∨
    ∃ t ∈ (ω : M) ^ (ω : M), ∀ x ∈ (ω : M) ^ (ω : M), (LII c t x ∈ B₀ ∨ LII c t x ∈ B₁) ∧
      (x ∈ A₀ → LII c t x ∈ B₁) ∧ (x ∈ A₁ → LII c t x ∈ B₀) := by
  rcases hAD.functional hM hc hci (fun x y => (y ∈ B₀ → x ∈ A₀) ∧ (y ∈ B₁ → x ∈ A₁))
    (by definability) with ⟨s, hs, h⟩ | ⟨t, ht, h⟩
  · exact .inl ⟨s, hs, fun w hw => (h w hw).2⟩
  · exact .inr ⟨t, ht, fun x hx => by have := (h x hx).2; tauto⟩

/-- Prefixing a letter to a response of the second player gives a contraction of the form `LI`. -/
lemma exists_LI_cons {c t n : M} (hc : c ∈ (ω : M) ^ finSeq (ω : M))
    (hci : ∀ s ∈ finSeq (ω : M), ∀ t ∈ finSeq (ω : M), c ‘ s = c ‘ t → s = t)
    (ht : t ∈ (ω : M) ^ (ω : M)) (hn : n ∈ (ω : M)) :
    ∃ s ∈ (ω : M) ^ (ω : M), ∀ x ∈ (ω : M) ^ (ω : M), LI c s x = cons n (LII c t x) := by
  classical
  obtain ⟨s, hs, hsr⟩ := exists_graph (X := (ω : M)) (Y := (ω : M))
    (fun m => if m = c ‘ ∅ then n else t ‘ m) (by
      change ℒₛₑₜ-relation (fun y m : M => y = if m = c ‘ ∅ then n else t ‘ m)
      simp only [eq_ite_iff]; clear * -; definability)
    fun m hm => by split_ifs; exacts [hn, value_mem ht hm]
  have hsv : ∀ m ∈ (ω : M), s ‘ m = if m = c ‘ ∅ then n else t ‘ m := fun m hm =>
    value_eq hs ((hsr _ _).2 ⟨hm, rfl⟩)
  refine ⟨s, hs, fun x hx => ?_⟩
  have hL := LII_mem hc ht hx
  have hL' := LI_mem hc hs hx
  obtain ⟨h₁, h₂, h₃⟩ := cons_real hn hL
  refine play_ext hL' h₁ fun k hk => ?_
  have hr := restrict_mem_finSeq hx hk
  rw [LI_digit hL' hk, hsv _ (value_mem hc hr)]
  rcases zero_or_succ k hk with rfl | ⟨m, hm, rfl⟩
  · rw [zero_def, restrict_empty_eq, ← zero_def, h₂]; simp [zero_def]
  · rw [h₃ m hm, LII_digit hL hm]
    refine ite_eq_right fun h => ?_
    have := hci _ hr _ (empty_mem_finSeq _) h
    have h₄ := domain_restrict_of_play hx hk
    rw [this, domain_empty] at h₄
    exact not_mem_empty (h₄ ▸ mem_succ_self m)

/-! ### Infinite compositions of contractions -/

/-- `Y(n)` is the image of `Y(n + 1)` under the contraction with the letter `r(n)`. -/
def IsChain (c S r Y : M) : Prop := Y ∈ ((ω : M) ^ (ω : M)) ^ (ω : M) ∧
  ∀ n ∈ (ω : M), Y ‘ n = LI c (S ‘ (r ‘ n)) (Y ‘ (succ n))

instance IsChain.definable : ℒₛₑₜ-relation₄[M] IsChain := by unfold IsChain; definability

lemma exists_chain {c S r : M} (hc : c ∈ (ω : M) ^ finSeq (ω : M))
    (hS : S ∈ ((ω : M) ^ (ω : M)) ^ (ω : M)) (hr : r ∈ (ω : M) ^ (ω : M)) : ∃ Y, IsChain c S r Y :=
        by
  obtain ⟨Y, hY, h⟩ := exists_responses hc (fun n => S ‘ (r ‘ n)) (by clear * -; definability)
    fun n hn => value_mem hS (value_mem hr hn)
  exact ⟨Y, hY, h⟩

lemma IsChain.unique {c S r Y Y' : M} (h : IsChain c S r Y) (h' : IsChain c S r Y')
    : Y ‘ 0 = Y' ‘ 0 :=
  responses_agree (i := 0) h.1 h'.1 h.2 h'.2 (fun _ _ _ => rfl) 0 zero_mem_ω (subset_refl _)

/-- Prefixing a letter to `r` applies the corresponding contraction to `Y(0)`. -/
lemma IsChain.cons {c S a r Y : M} (hc : c ∈ (ω : M) ^ finSeq (ω : M))
    (hS : S ∈ ((ω : M) ^ (ω : M)) ^ (ω : M)) (ha : a ∈ (ω : M)) (hr : r ∈ (ω : M) ^ (ω : M))
    (h : IsChain c S r Y) : ∃ Y', IsChain c S (cons a r) Y' ∧ Y' ‘ 0 = LI c (S ‘ a) (Y ‘ 0) := by
  obtain ⟨hcr, hc0, hcs⟩ := cons_real ha hr
  obtain ⟨Y', hY'⟩ := exists_chain hc hS hcr
  refine ⟨Y', hY', ?_⟩
  -- the tail of `Y'` is a chain for `r`
  obtain ⟨Z, hZ, hZr⟩ := exists_graph (X := (ω : M)) (Y := (ω : M) ^ (ω : M))
      (fun n => Y' ‘ (succ n))
    (by clear * -; definability) fun n hn => value_mem hY'.1 (ω_succ_closed hn)
  have hZv : ∀ n ∈ (ω : M), Z ‘ n = Y' ‘ (succ n) := fun n hn => value_eq hZ ((hZr _ _).2 ⟨hn, rfl⟩)
  have : IsChain c S r Z := ⟨hZ, fun n hn => by
    rw [hZv n hn, hZv _ (ω_succ_closed hn), hY'.2 _ (ω_succ_closed hn), hcs n hn]⟩
  rw [hY'.2 0 zero_mem_ω, hc0, ← hZv 0 zero_mem_ω, this.unique h]

/-- **The coloring lemma for contractions**, the form used for the separation property and for
countable unions. `Z m x`: the real `x` has the color `m`. The contractions are `LI c (S(a))`.
-/
theorem AD.no_colored_contractions (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) {c S : M}
    (hc : c ∈ (ω : M) ^ finSeq (ω : M)) (hS : S ∈ ((ω : M) ^ (ω : M)) ^ (ω : M))
    (Z : M → M → Prop) (hZ : ℒₛₑₜ-relation Z)
    (hcov : ∀ x ∈ (ω : M) ^ (ω : M), ∃ m ∈ (ω : M), Z m x)
    (hdis : ∀ x ∈ (ω : M) ^ (ω : M), Z 0 x → ¬ Z 1 x)
    (hL : ∀ a ∈ (ω : M),
      (∀ x ∈ (ω : M) ^ (ω : M), (Z 0 x → Z 0 (LI c (S ‘ a) x)) ∧ (Z 1 x → Z 1 (LI c (S ‘ a) x))) ∨
      ∀ x ∈ (ω : M) ^ (ω : M), (Z 0 x → Z 1 (LI c (S ‘ a) x)) ∧ (Z 1 x → Z 0 (LI c (S ‘ a) x)))
    (hflip : ∃ a ∈ (ω : M), ∀ x ∈ (ω : M) ^ (ω : M),
      (Z 0 x → Z 1 (LI c (S ‘ a) x)) ∧ (Z 1 x → Z 0 (LI c (S ‘ a) x)))
    (hin : ∀ m ∈ (ω : M), ∃ a ∈ (ω : M), (∀ x ∈ (ω : M) ^ (ω : M), Z m x → Z 0 (LI c (S ‘ a) x)) ∨
      ∀ x ∈ (ω : M) ^ (ω : M), Z m x → Z 1 (LI c (S ‘ a) x)) : False := by
  -- the step: from `Z m x → Z m' (LI c (S a) x)` to the colors of sequences
  let W : M → M → Prop := fun m r => ∃ Y, IsChain c S r Y ∧ Z m (Y ‘ 0)
  have hst : ∀ a ∈ (ω : M), ∀ m m', (∀ x ∈ (ω : M) ^ (ω : M), Z m x → Z m' (LI c (S ‘ a) x)) →
      ∀ r ∈ (ω : M) ^ (ω : M), W m r → W m' (ADPlus.cons a r) := by
    rintro a ha m m' h r hr ⟨Y, hY, hm⟩
    obtain ⟨Y', hY', h0⟩ := hY.cons hc hS ha hr
    exact ⟨Y', hY', h0 ▸ h _ (value_mem hY.1 zero_mem_ω) hm⟩
  refine hAD.coloring hM hDC W (by unfold W; clear * - hZ; definability) (fun r hr => ?_)
    (fun r hr h h' => ?_) (fun a ha => ?_) ?_ fun m hm => ?_
  · obtain ⟨Y, hY⟩ := exists_chain hc hS hr
    obtain ⟨m, hm, h⟩ := hcov _ (value_mem hY.1 zero_mem_ω)
    exact ⟨m, hm, Y, hY, h⟩
  · obtain ⟨Y, hY, h⟩ := h
    obtain ⟨Y', hY', h'⟩ := h'
    rw [hY'.unique hY] at h'; exact hdis _ (value_mem hY.1 zero_mem_ω) h h'
  · exact (hL a ha).imp (fun h r hr => ⟨hst a ha _ _ (fun x hx => (h x hx).1) r hr,
      hst a ha _ _ (fun x hx => (h x hx).2) r hr⟩) fun h r hr =>
      ⟨hst a ha _ _ (fun x hx => (h x hx).1) r hr, hst a ha _ _ (fun x hx => (h x hx).2) r hr⟩
  · obtain ⟨a, ha, h⟩ := hflip
    exact ⟨a, ha, fun r hr => ⟨hst a ha _ _ (fun x hx => (h x hx).1) r hr,
      hst a ha _ _ (fun x hx => (h x hx).2) r hr⟩⟩
  · obtain ⟨a, ha, h⟩ := hin m hm
    exact ⟨a, ha, h.imp (hst a ha _ _) (hst a ha _ _)⟩

/-! ### The strategy order -/

/-- Player I has strategies `s`, `s'` in the games for `B` and `B'`, and for `B` and the complement
of `B'`. -/
def SPrec (c B' B : M) : Prop := ∃ s ∈ (ω : M) ^ (ω : M), ∃ t ∈ (ω : M) ^ (ω : M),
  ∀ w ∈ (ω : M) ^ (ω : M), (LI c s w ∈ B ↔ w ∉ B') ∧ (LI c t w ∈ B ↔ w ∈ B')

instance SPrec.definable : ℒₛₑₜ-relation₃[M] SPrec := by unfold SPrec; definability

/-- Every nonempty surjective image `S` of the reals has an `SPrec`-minimal element. -/
theorem AD.sPrec_wellfounded (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) {c S : M}
    (hc : c ∈ (ω : M) ^ finSeq (ω : M)) (hS : IsRealImage S) (hne : ∃ B, B ∈ S) :
    ∃ B ∈ S, ∀ C ∈ S, ¬ SPrec c C B := by
  by_contra! hcon
  obtain ⟨C₀, hC₀⟩ := hne
  let R : M := (ω : M) ^ (ω : M)
  let X : M := S ×ˢ (R ×ˢ R)
  have hX : IsRealImage X := hS.prod (isRealImage_reals.prod isRealImage_reals)
  let Win : M → M → Prop := fun q q' => ∀ w ∈ R,
    (LI c (kpair.π₁ (kpair.π₂ q')) w ∈ kpair.π₁ q ↔ w ∉ kpair.π₁ q') ∧
      (LI c (kpair.π₂ (kpair.π₂ q')) w ∈ kpair.π₁ q ↔ w ∈ kpair.π₁ q')
  have hWin : ℒₛₑₜ-relation Win := by unfold Win; clear * -; definability
  obtain ⟨E, hE⟩ := separation_exists (X ×ˢ X) (fun p => Win (kpair.π₁ p) (kpair.π₂ p))
    (by clear * - hWin; definability)
  have hid := identity_mem_function (ω : M)
  obtain ⟨f, hf, hfE⟩ := hDC.chain hX E
    ⟨⟨C₀, ⟨identity ω, identity ω⟩ₖ⟩ₖ, by simp only [X, kpair_mem_iff]; exact ⟨hC₀, hid, hid⟩⟩
    fun q hq => by
      obtain ⟨B, hB, r, hr, rfl⟩ := mem_prod_iff.1 hq
      obtain ⟨B', hB', s, hs, t, ht, h⟩ := hcon B hB
      have hq' : ⟨B', ⟨s, t⟩ₖ⟩ₖ ∈ X := by simp only [X, kpair_mem_iff]; exact ⟨hB', hs, ht⟩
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

/-- `AD.wadge_wellfounded` is a corollary. -/
example (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) {S : M}
    (hS : ∀ B ∈ S, B ⊆ (ω : M) ^ (ω : M)) (hne : ∃ B, B ∈ S) : ∃ B ∈ S, ∀ C ∈ S, ¬ WLT C B := by
  obtain ⟨C₀, hC₀⟩ := hne
  obtain ⟨c, hc, hci⟩ := exists_injection (M := M)
  obtain ⟨S₀, hS₀⟩ := separation_exists S (fun B => WLE B C₀) wle_left_definable
  obtain ⟨B, hB, hmin⟩ := hAD.sPrec_wellfounded hM hDC hc
    (isRealImage_wle C₀ fun B hB => ((hS₀ B).1 hB).2) ⟨C₀, (hS₀ _).2 ⟨hC₀, WLE.refl (hS _ hC₀)⟩⟩
  obtain ⟨hBS, hBC⟩ := (hS₀ B).1 hB
  exact ⟨B, hBS, fun C hC hlt => hmin C ((hS₀ C).2 ⟨hC, hlt.1.trans hBC⟩)
    (hlt.strategies hM hAD hc hci (hS B hBS))⟩

end ADPlus
