import ADPlus.PointclassAtCut

/-!
# Countable unions

The pointclass whose dual has the
separation property is closed under countable unions, provided it is closed under finite unions
(`IsPt.iUnion_wle`). Steel proved this with other methods. -/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {K : Set M}

/-- Every image of `ℝ` under a continuous function that is contained in `X` has bounded norm. -/
def IsBdd (κ φ X : M) : Prop := ∀ L ∈ ((ω : M) ^ (ω : M)) ^ ((ω : M) ^ (ω : M)), Cont L →
  (∀ w ∈ (ω : M) ^ (ω : M), L ‘ w ∈ X) → ∃ α ∈ κ, ∀ w ∈ (ω : M) ^ (ω : M), L ‘ w ∈ lev φ α

instance IsBdd.definable : ℒₛₑₜ-relation₃[M] IsBdd := by unfold IsBdd; definability

/-- The two relations of the norm, as sets of reals: `x ≤* y` and `x <* y`. -/
noncomputable def leS (j φ A : M) : M := {x ∈ (ω : M) ^ (ω : M) ; nth j x 0 ∈ A ∧
  (nth j x 1 ∉ A ∨ φ ‘ (nth j x 0) ⊆ φ ‘ (nth j x 1))}
noncomputable def ltS (j φ A : M) : M := {x ∈ (ω : M) ^ (ω : M) ; nth j x 0 ∈ A ∧
  (nth j x 1 ∉ A ∨ φ ‘ (nth j x 0) ∈ φ ‘ (nth j x 1))}

namespace IsPt
variable {ρ lam A : M}

/-- If `Γ̌` has the separation property, it is closed under projections. -/
theorem exists_real (h : IsPt K ρ lam A) (hK : IsCutClass K) (hM : M ⊨ ZF) (hAD : AD M)
    (hDC : DCReal M) (hsep : SepProp K (((ω : M) ^ (ω : M)) \ A)) {j W U : M} (hj : IsCoding j)
    (hjK : j ∈ K) (hW : WLE W (((ω : M) ^ (ω : M)) \ A))
    (hU : ∀ y, y ∈ U ↔ y ∈ (ω : M) ^ (ω : M) ∧ ∃ z ∈ (ω : M) ^ (ω : M), rpair j y z ∈ W) :
    WLE U (((ω : M) ^ (ω : M)) \ A) := by
  by_contra hcon
  have hUR : U ⊆ (ω : M) ^ (ω : M) := fun y hy => ((hU y).1 hy).1
  have hle := (h.compl hM hAD hDC).wle_compl hM hAD hUR hcon
  rw [sdiff_sdiff_reals h.sub] at hle
  obtain ⟨g, hg, hgc, hgA⟩ := wadgeLE_iff.1 hle
  have hgd : ℒₛₑₜ-function₁ (fun x : M => g ‘ x) := by clear * -; definability
  have hgC : ContFn (fun x : M => g ‘ x) := ⟨fun x hx => value_mem hg hx, hgc⟩
  have hn₀ := ContFn.nth hj (zero_mem_ω (V := M))
  have hn₁ := ContFn.nth hj (one_mem_ω (V := M))
  obtain ⟨P, hP⟩ := separation_exists ((ω : M) ^ (ω : M))
    (fun w => rpair j (g ‘ (nth j w 0)) (nth j w 1) ∈ W) (by clear * -; definability)
  obtain ⟨Q, hQ⟩ := separation_exists ((ω : M) ^ (ω : M))
    (fun w => nth j w 0 ∈ ((ω : M) ^ (ω : M)) \ A) (by clear * -; definability)
  have hPW : WLE P W := (ContFn.rpair hj (hgC.comp hn₀ (by clear * -; definability)) hn₁).wle
    (by clear * -; definability) hP
  have hQA : WLE Q (((ω : M) ^ (ω : M)) \ A) := hn₀.wle (by clear * -; definability) hQ
  obtain ⟨C, hCK, hCR, hPC, hQC⟩ := hsep P Q (hPW.trans hW) hQA fun w hw hw' => by
    obtain ⟨hwR, hw⟩ := (hP w).1 hw
    have h₀ := nth_mem hj hwR (zero_mem_ω (V := M))
    refine (mem_sdiff_iff.1 ((hQ w).1 hw').2).2 ((hgA _).2 ⟨h₀, (hU _).2 ⟨value_mem hg h₀, _,
      nth_mem hj hwR (one_mem_ω (V := M)), hw⟩⟩)
  have key : ∀ x, x ∈ A ↔ x ∈ (ω : M) ^ (ω : M) ∧ ∃ z ∈ (ω : M) ^ (ω : M), rpair j x z ∈ C :=
      fun x => by
    constructor
    · intro hx
      obtain ⟨hxR, hx⟩ := (hgA x).1 hx
      obtain ⟨-, z, hz, h'⟩ := (hU _).1 hx
      exact ⟨hxR, z, hz, hPC _ ((hP _).2 ⟨rpair_mem hj hxR hz, by
        rwa [nth_rpair₀ hj hxR hz, nth_rpair₁ hj hxR hz]⟩)⟩
    · rintro ⟨hxR, z, hz, h'⟩
      by_contra hxA
      exact hQC _ ((hQ _).2 ⟨rpair_mem hj hxR hz, by
        rw [nth_rpair₀ hj hxR hz]; exact mem_sdiff_iff.2 ⟨hxR, hxA⟩⟩) h'
  have hAK : A ∈ K := hK.closed.mem_of_unique (P := fun A => ∀ x, x ∈ A ↔ x ∈ (ω : M) ^ (ω : M) ∧
    ∃ z ∈ (ω : M) ^ (ω : M), rpair j x z ∈ C) (by clear * - hCK hjK; kdefinability) key
      fun A' h' => by ext x; rw [h', key]
  have := (h.cut.mem_iff A h.sub).1 hAK
  rw [h.rk] at this; exact mem_irrefl _ this

/-- If all pairs `(A, D(n))` are separable and the `D(n)` cover the complement of `A`, then `A ∈ K`.
Countable choice for reals is needed, to choose codes of the separating sets. -/
theorem exists_insep (h : IsPt K ρ lam A) (hK : IsCutClass K) (hM : M ⊨ ZF) (hAD : AD M)
    (hDC : DCReal M) (hcf : UncountableCof lam) (D : M)
    (hcov : ∀ x ∈ (ω : M) ^ (ω : M), (x ∉ A ↔ ∃ n ∈ (ω : M), x ∈ D ‘ n)) :
    ∃ k ∈ (ω : M), ¬ KSep K A (D ‘ k) := by
  by_contra! hcon
  obtain ⟨e, -, he⟩ := hK.enum
  have hKd := hK.definable
  obtain ⟨f, hf, hfs⟩ := hDC.exists_seq (fun n r => r ∈ (ω : M) ^ (ω : M) ∧
      ∃ C, C = cpre e r A ∧ C ∈ K ∧ A ⊆ C ∧ ∀ y ∈ D ‘ n, y ∉ C) (by clear * - hKd; definability)
    (fun n hn => by
      obtain ⟨C, hCK, hCR, hAC, hDC⟩ := hcon n hn
      obtain ⟨r, hr, rfl⟩ := ((h.mem_iff hM hAD ‹_› hCR).1 hCK).1.exists_cpre he
      exact ⟨r, hr, _, rfl, hCK, hAC, hDC⟩) fun _ _ h => h.1
  have hc : ((ω : M) ^ (ω : M)) \ A ∈ K := by
    refine h.cut.iUnion_mem hK hM hAD hDC hcf (fun n => ((ω : M) ^ (ω : M)) \ cpre e (f ‘ n) A)
      (by clear * -; definability) (fun n hn => ?_) fun x => ?_
    · obtain ⟨-, C, rfl, hCK, -⟩ := hfs n hn
      exact ⟨sdiff_subset_reals _, hK.compl_mem hCK⟩
    · rw [mem_sdiff_iff]
      constructor
      · rintro ⟨hx, hxA⟩
        obtain ⟨n, hn, hxn⟩ := (hcov x hx).1 hxA
        obtain ⟨-, C, rfl, -, -, h'⟩ := hfs n hn
        exact ⟨n, hn, mem_sdiff_iff.2 ⟨hx, h' x hxn⟩⟩
      · rintro ⟨n, hn, hx⟩
        obtain ⟨-, C, rfl, -, h', -⟩ := hfs n hn
        obtain ⟨hx, hxC⟩ := mem_sdiff_iff.1 hx
        exact ⟨hx, fun hA => hxC (h' x hA)⟩
  have hAK := hK.compl_mem hc
  rw [sdiff_sdiff_reals h.sub] at hAK
  have := (h.cut.mem_iff A h.sub).1 hAK
  rw [h.rk] at this; exact mem_irrefl _ this

/-- `LI c s` maps `Q₀` into `P₀` and `Q₁` into `P₁`. -/
def _root_.ADPlus.MapsPair (c Q₀ Q₁ P₀ P₁ s : M) : Prop := ∀ x ∈ (ω : M) ^ (ω : M),
  (x ∈ Q₀ → LI c s x ∈ P₀) ∧ (x ∈ Q₁ → LI c s x ∈ P₁)

/-- The letters of the coloring: letter `0` exchanges `A` and `D(k)`; letter `n + 1` maps `D(k) ∪
D(n)` into `D(k)` and `A` into `A`. -/
theorem exists_letters (h : IsPt K ρ lam A) (hM : M ⊨ ZF) (hAD : AD M)
    (hDC : DCReal M) (hun : ∀ X Y, WLE X A → WLE Y A → WLE (X ∪ Y) A)
    {c k : M} (hc : c ∈ (ω : M) ^ finSeq (ω : M))
    (hci : ∀ s ∈ finSeq (ω : M), ∀ t ∈ finSeq (ω : M), c ‘ s = c ‘ t → s = t) (D : M)
    (hDA : ∀ n ∈ (ω : M), WLE (D ‘ n) A) (hdis : ∀ n ∈ (ω : M), ∀ x ∈ A, x ∉ D ‘ n)
    (hk : k ∈ (ω : M)) (hkA : ¬ KSep K A (D ‘ k)) : ∃ S ∈ ((ω : M) ^ (ω : M)) ^ (ω : M),
      (∀ x ∈ (ω : M) ^ (ω : M), (x ∈ A → LI c (S ‘ 0) x ∈ D ‘ k) ∧
          (x ∈ D ‘ k → LI c (S ‘ 0) x ∈ A)) ∧
      ∀ n ∈ (ω : M), ∀ x ∈ (ω : M) ^ (ω : M), (x ∈ A → LI c (S ‘ (succ n)) x ∈ A) ∧
        (x ∈ D ‘ k ∪ D ‘ n → LI c (S ‘ (succ n)) x ∈ D ‘ k) := by
  have hAA := WLE.refl h.sub
  obtain ⟨S, hS, hSs⟩ := hDC.exists_seq (fun a s => s ∈ (ω : M) ^ (ω : M) ∧
      ((a = 0 ∧ MapsPair c A (D ‘ k) (D ‘ k) A s) ∨
        ∃ n ∈ (ω : M), a = succ n ∧ MapsPair c A (D ‘ k ∪ D ‘ n) A (D ‘ k) s)) (by
      clear * -; unfold MapsPair
      refine .and ?_ (.or (.and ?_ ?_) (.exs (.and ?_ (.and ?_ ?_)))) <;> definability)
    (fun a ha => by
      rcases zero_or_succ a ha with rfl | ⟨n, hn, rfl⟩
      · obtain ⟨s, hs, h'⟩ := h.insep hM hAD hDC hc hci hkA h.sub (hDA k hk).subset
          (fun x hx hx' => hdis k hk x hx' hx) (hDA k hk) hAA
        exact ⟨s, hs, .inl ⟨rfl, fun x hx => ⟨(h' x hx).2, (h' x hx).1⟩⟩⟩
      · obtain ⟨s, hs, h'⟩ := h.insep hM hAD hDC hc hci hkA h.sub (hDA k hk).subset
          (fun x hx hx' => (mem_union_iff.1 hx').elim (hdis k hk x hx) (hdis n hn x hx)) hAA
          (hun _ _ (hDA k hk) (hDA n hn))
        exact ⟨s, hs, .inr ⟨n, hn, rfl, h'⟩⟩) fun _ _ h => h.1
  refine ⟨S, hS, ?_, fun n hn => ?_⟩
  · rcases (hSs 0 zero_mem_ω).2 with ⟨-, h'⟩ | ⟨n, -, h', -⟩
    exacts [h', absurd h'.symm (succ_ne_zero n)]
  · rcases (hSs _ (ω_succ_closed hn)).2 with ⟨h', -⟩ | ⟨m, -, h', h''⟩
    exacts [absurd h' (succ_ne_zero n), succ_inj.1 h' ▸ h'']

/-- The coloring argument. The colors `n + 2` need not be exclusive. -/
theorem partition_false (h : IsPt K ρ lam A) (hK : IsCutClass K) (hM : M ⊨ ZF) (hAD : AD M)
    (hDC : DCReal M) (hcf : UncountableCof lam) (hun : ∀ X Y, WLE X A → WLE Y A → WLE (X ∪ Y) A)
    {c : M} (hc : c ∈ (ω : M) ^ finSeq (ω : M))
    (hci : ∀ s ∈ finSeq (ω : M), ∀ t ∈ finSeq (ω : M), c ‘ s = c ‘ t → s = t) (D : M)
    (hDA : ∀ n ∈ (ω : M), WLE (D ‘ n) A)
    (hcov : ∀ x ∈ (ω : M) ^ (ω : M), (x ∉ A ↔ ∃ n ∈ (ω : M), x ∈ D ‘ n)) : False := by
  obtain ⟨k, hk, hkA⟩ := h.exists_insep hK hM hAD hDC hcf D hcov
  have hdis : ∀ n ∈ (ω : M), ∀ x ∈ A, x ∉ D ‘ n := fun n hn x hx hxn =>
    (hcov x (h.sub x hx)).2 ⟨n, hn, hxn⟩ hx
  obtain ⟨S, hS, hS0, hSs'⟩ := h.exists_letters hM hAD hDC hun hc hci D hDA hdis hk hkA
  let Z : M → M → Prop := fun m x => (m = 0 ∧ x ∈ A) ∨ (m = 1 ∧ x ∈ D ‘ k) ∨
    ∃ n ∈ (ω : M), m = succ (succ n) ∧ x ∈ D ‘ n
  have h10 : (1 : M) ≠ 0 := FFL.FirstOrder.SetTheory.one_ne_zero
  have hs1 : ∀ n : M, succ (succ n) ≠ 1 := fun n h' => succ_ne_zero n (succ_inj.1 h')
  have z0 : ∀ x, Z 0 x ↔ x ∈ A := fun x => by
    simp [Z, h10.symm, fun n : M => (succ_ne_zero (succ n)).symm]
  have z1 : ∀ x, Z 1 x ↔ x ∈ D ‘ k := fun x => by simp [Z, h10, fun n : M => (hs1 n).symm]
  have hfix : ∀ n ∈ (ω : M), ∀ x ∈ (ω : M) ^ (ω : M),
      (Z 0 x → Z 0 (LI c (S ‘ (succ n)) x)) ∧ (Z 1 x → Z 1 (LI c (S ‘ (succ n)) x)) :=
          fun n hn x hx => by
    rw [z0, z1, z0, z1]
    exact ⟨(hSs' n hn x hx).1, fun h' => (hSs' n hn x hx).2 (mem_union_iff.2 (.inl h'))⟩
  have hswap : ∀ x ∈ (ω : M) ^ (ω : M),
      (Z 0 x → Z 1 (LI c (S ‘ 0) x)) ∧ (Z 1 x → Z 0 (LI c (S ‘ 0) x)) := fun x hx => by
    rw [z0, z1, z0, z1]; exact hS0 x hx
  have h1 := ω_succ_closed (zero_mem_ω (V := M))
  refine hAD.no_colored_contractions hM hDC hc hS Z ?_ (fun x hx => ?_) (fun x _ h₁ h₂ =>
    hdis k hk x ((z0 x).1 h₁) ((z1 x).1 h₂)) (fun a ha => ?_) ⟨0, zero_mem_ω, hswap⟩ fun m hm => ?_
  · unfold Z; clear * -; definability
  · by_cases hxA : x ∈ A
    · exact ⟨0, zero_mem_ω, (z0 x).2 hxA⟩
    · obtain ⟨n, hn, hxn⟩ := (hcov x hx).1 hxA
      exact ⟨_, ω_succ_closed (ω_succ_closed hn), .inr (.inr ⟨n, hn, rfl, hxn⟩)⟩
  · rcases zero_or_succ a ha with rfl | ⟨n, hn, rfl⟩
    exacts [.inr hswap, .inl (hfix n hn)]
  · rcases zero_or_succ m hm with rfl | ⟨m, _, rfl⟩
    · exact ⟨_, h1, .inl fun x hx => (hfix 0 zero_mem_ω x hx).1⟩
    rename_i hm'
    rcases zero_or_succ m hm' with rfl | ⟨n, hn, rfl⟩
    · exact ⟨_, h1, .inr fun x hx => (hfix 0 zero_mem_ω x hx).2⟩
    · refine ⟨_, ω_succ_closed hn, .inr fun x hx h' => (z1 _).2 ?_⟩
      rcases h' with ⟨h', -⟩ | ⟨h', -⟩ | ⟨n', -, h', hxn⟩
      · exact absurd h' (succ_ne_zero _)
      · exact absurd h' (hs1 n)
      · rw [← succ_inj.1 (succ_inj.1 h')] at hxn
        exact (hSs' n hn x hx).2 (mem_union_iff.2 (.inr hxn))

/-- Closure under binary unions implies closure under countable unions. -/
theorem iUnion_wle (h : IsPt K ρ lam A) (hK : IsCutClass K) (hM : M ⊨ ZF) (hAD : AD M)
    (hDC : DCReal M)
    (hcf : UncountableCof lam) (hun : ∀ X Y, WLE X A → WLE Y A → WLE (X ∪ Y) A) (B : M → M)
    (hBd : ℒₛₑₜ-function₁ B) (hB : ∀ n ∈ (ω : M), WLE (B n) A) {U : M}
    (hU : ∀ x, x ∈ U ↔ ∃ n ∈ (ω : M), x ∈ B n) : WLE U A := by
  by_contra hcon
  obtain ⟨c, hc, hci⟩ := exists_injection (M := M)
  have hUR : U ⊆ (ω : M) ^ (ω : M) := fun x hx => by
    obtain ⟨n, hn, hx⟩ := (hU x).1 hx; exact (hB n hn).subset x hx
  obtain ⟨g, hg, hgc, hgA⟩ := wadgeLE_iff.1 (h.wle_compl hM hAD hUR hcon)
  -- `D(n)` is the preimage of `B(n)`; these sets cover the complement of `A`
  obtain ⟨Y, hY⟩ := replacement_exists (ω : M) B hBd
  obtain ⟨T, hT⟩ := separation_exists ((ω : M) ×ˢ ((ω : M) ^ (ω : M)))
    (fun p => g ‘ (kpair.π₂ p) ∈ B (kpair.π₁ p)) (by clear * - hBd; definability)
  obtain ⟨D, hD⟩ := exists_graph' (ω : M) (sec T) (by clear * -; definability)
  have hD' : ∀ n ∈ (ω : M), ∀ x, x ∈ D ‘ n ↔ x ∈ (ω : M) ^ (ω : M) ∧ g ‘ x ∈ B n := fun n hn x => by
    rw [hD n hn, mem_sec_iff, hT, kpair_mem_iff]; simp only [kpair.π₁_kpair, kpair.π₂_kpair]; tauto
  have hgC : ContFn (fun x : M => g ‘ x) := ⟨fun x hx => value_mem hg hx, hgc⟩
  have hDA : ∀ n ∈ (ω : M), WLE (D ‘ n) A := fun n hn =>
    (hgC.wle (by clear * -; definability) (hD' n hn)).trans (hB n hn)
  have hcov : ∀ x ∈ (ω : M) ^ (ω : M), (x ∉ A ↔ ∃ n ∈ (ω : M), x ∈ D ‘ n) := fun x hx => by
    have h₁ := hgA x
    rw [mem_sdiff_iff, and_iff_right hx, and_iff_right hx, hU] at h₁
    rw [h₁]; exact exists_congr fun n => and_congr_right fun hn =>
        by rw [hD' n hn, and_iff_right hx]
  exact h.partition_false hK hM hAD hDC hcf hun hc hci D (fun n hn => hDA n hn) hcov

end IsPt

/-- Bounded representations can be pulled back along continuous functions. -/
lemma exists_bdd_preimage {κ ψ X X' g : M} (hK : IsCutClass K)
    (hg : g ∈ ((ω : M) ^ (ω : M)) ^ ((ω : M) ^ (ω : M))) (hgc : Cont g)
    (hX' : ∀ x, x ∈ X' ↔ x ∈ (ω : M) ^ (ω : M) ∧ g ‘ x ∈ X) (hψ : KRep K κ ψ X) (hb : IsBdd κ ψ X) :
    ∃ φ, KRep K κ φ X' ∧ IsBdd κ φ X' := by
  obtain ⟨φ, hφ, hφr⟩ := exists_graph (X := X') (Y := κ) (fun x => ψ ‘ (g ‘ x))
    (by clear * -; definability) fun x hx => value_mem hψ.fn ((hX' x).1 hx).2
  have hv : ∀ x ∈ X', φ ‘ x = ψ ‘ (g ‘ x) := fun x hx => value_eq hφ ((hφr _ _).2 ⟨hx, rfl⟩)
  have hlev : ∀ α x, x ∈ lev φ α ↔ x ∈ (ω : M) ^ (ω : M) ∧ g ‘ x ∈ lev ψ α := fun α x => by
    rw [mem_lev_iff, domain_eq_of_mem_function hφ, hψ.mem_lev]
    constructor
    · rintro ⟨hx, h⟩; rw [hv x hx] at h; exact ⟨((hX' x).1 hx).1, ((hX' x).1 hx).2, h⟩
    · rintro ⟨hx, h₁, h₂⟩
      have hx' := (hX' x).2 ⟨hx, h₁⟩; exact ⟨hx', by rwa [hv x hx']⟩
  refine ⟨φ, ⟨hφ, fun x hx => ((hX' x).1 hx).1, fun α hα => hK.wle_mem
    (wadgeLE_iff.2 ⟨g, hg, hgc, hlev α⟩) (hψ.mem α hα)⟩, fun L hL hLc hLX => ?_⟩
  obtain ⟨α, hα, h⟩ := hb (compose L g) (compose_function hL hg) (Cont.comp hL hg hLc hgc)
      fun w hw => by
    rw [value_compose hL hg hw]; exact ((hX' _).1 (hLX w hw)).2
  exact ⟨α, hα, fun w hw => (hlev α _).2 ⟨value_mem hL hw, value_compose hL hg hw ▸ h w hw⟩⟩

/-! ### Relations used for the cofinality of the cut -/

/-- `F_e(x) ≤* F_i(x)`, and `Q` is wrong about `F_{e'}(x) ≤* F_e(x)`. -/
def NRel (j F φ A i Q e e' x : M) : Prop := rpair j (rev F e x) (rev F i x) ∈ leS j φ A ∧
  ((⟨e', e⟩ₖ ∈ Q ∧ rpair j (rev F e x) (rev F e' x) ∈ ltS j φ A) ∨
    (⟨e', e⟩ₖ ∉ Q ∧ rpair j (rev F e' x) (rev F e x) ∈ leS j φ A))

/-- Every nonempty set on which `Q` is reflexive has a `Q`-least element. -/
def IsQ (Q : M) : Prop := Q ⊆ (ω : M) ×ˢ (ω : M) ∧ ∀ S : M, (∀ e ∈ S, ⟨e, e⟩ₖ ∈ Q) → (∃ e, e ∈ S) →
  ∃ b ∈ S, ∀ a ∈ S, ⟨b, a⟩ₖ ∈ Q

/-- The prewellordering of `ω` at `x` given by the norm below `α`. -/
noncomputable def Lx (F φ α x : M) : M := {p ∈ (ω : M) ×ˢ (ω : M) ;
  rev F (kpair.π₁ p) x ∈ lev φ α ∧ rev F (kpair.π₂ p) x ∈ lev φ α ∧
    φ ‘ (rev F (kpair.π₁ p) x) ⊆ φ ‘ (rev F (kpair.π₂ p) x)}

end ADPlus
