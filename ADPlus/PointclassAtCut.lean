import ADPlus.NormRepresentation

/-!
# The two pointclasses at the cut

`IsPt K ρ lam A`: the set `A` has the rank `lam` and
is not reducible to its complement. One of the two pointclasses given by `A` and its complement has
the separation property (`IsPt.sep_or`; Larson, Theorem 4.2, without the property of Baire for other
sets than those needed). -/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {K : Set M}

/-- `A` has rank `lam` and is not reducible to its
complement. All later lemmas are applied to `A` and to its complement. -/
structure IsPt (K : Set M) (ρ lam A : M) : Prop where
  cut : IsCut K ρ lam
  sub : A ⊆ (ω : M) ^ (ω : M)
  rk : ρ ‘ A = lam
  nsd : ¬ WLE A (((ω : M) ^ (ω : M)) \ A)

/-- `X` and `Y` are separated by a set of reals in `K`. -/
def KSep (K : Set M) (X Y : M) : Prop :=
  ∃ C ∈ K, C ⊆ (ω : M) ^ (ω : M) ∧ X ⊆ C ∧ ∀ y ∈ Y, y ∉ C

namespace IsPt
variable {ρ lam A : M} (h : IsPt K ρ lam A) (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M)
include h

include hM hAD hDC in
lemma compl : IsPt K ρ lam (((ω : M) ^ (ω : M)) \ A) :=
  ⟨h.cut, sdiff_subset_reals A, by rw [h.cut.rk.compl hM hAD hDC h.sub, h.rk], fun h' => h.nsd (by
    have := h'.compl; rwa [sdiff_sdiff_reals h.sub] at this)⟩

set_option linter.unusedSectionVars false in
include hM hAD in
lemma wle_compl {X : M} (hX : X ⊆ (ω : M) ^ (ω : M)) (h' : ¬ WLE X A) :
    WLE (((ω : M) ^ (ω : M)) \ A) X := (hAD.wadge hM A hX).resolve_left h'

include hM hAD hDC in
lemma wle_of_not_mem {X : M} (hX : X ⊆ (ω : M) ^ (ω : M)) (hXK : X ∉ K) :
    WLE A X ∨ WLE (((ω : M) ^ (ω : M)) \ A) X := by
  refine h.cut.rk.wle_or hM hAD hDC h.sub hX ?_
  have := h.cut.ord
  have := h.cut.rk.isOrdinal hX
  rw [h.rk]
  rcases IsOrdinal.mem_trichotomy (α := lam) (β := ρ ‘ X) with h' | h' | h'
  exacts [IsOrdinal.toIsTransitive.transitive _ h', h' ▸ subset_refl _,
    absurd ((h.cut.mem_iff X hX).2 h') hXK]

include hM hAD hDC in
/-- `Λ = Γ ∩ Γ̌`. -/
lemma mem_iff {X : M} (hX : X ⊆ (ω : M) ^ (ω : M)) :
    X ∈ K ↔ WLE X A ∧ WLE X (((ω : M) ^ (ω : M)) \ A) := by
  constructor
  · intro hXK
    have hr := (h.cut.mem_iff X hX).1 hXK
    have hlt : ∀ B, ρ ‘ B = lam → B ⊆ (ω : M) ^ (ω : M) → ¬ WLE B X := fun B hB hBs hle => by
      have := h.cut.rk.le_of_wle hX hle
      rw [hB] at this; exact mem_irrefl _ (this _ hr)
    have hc := h.compl hM hAD hDC
    constructor <;> by_contra hcon
    · exact hlt _ hc.rk hc.sub (h.wle_compl hM hAD hX hcon)
    · have := hc.wle_compl hM hAD hX hcon
      rw [sdiff_sdiff_reals h.sub] at this; exact hlt _ h.rk h.sub this
  · rintro ⟨h₁, h₂⟩
    by_contra hXK
    rcases h.wle_of_not_mem hM hAD hDC hX hXK with h' | h'
    · exact h.nsd (h'.trans h₂)
    · have h₃ := h'.trans h₁
      have := h₃.compl
      rw [sdiff_sdiff_reals h.sub] at this; exact h.nsd this

include hM hAD in
/-- The Lipschitz form of reducibility to `A`. -/
lemma exists_LII {c : M} (hc : c ∈ (ω : M) ^ finSeq (ω : M))
    (hci : ∀ s ∈ finSeq (ω : M), ∀ t ∈ finSeq (ω : M), c ‘ s = c ‘ t → s = t) {X : M}
        (hX : WLE X A) :
    ∃ t ∈ (ω : M) ^ (ω : M), ∀ x ∈ (ω : M) ^ (ω : M), (x ∈ X ↔ LII c t x ∈ A) := by
  rcases hAD.functional hM hc hci (fun x y => x ∈ X ↔ y ∉ A) (by clear * -; definability) with
    ⟨s, -, hs⟩ | ⟨t, ht, h'⟩
  · have := ((wle_of_LI hs).trans hX).compl
    rw [sdiff_sdiff_reals h.sub] at this; exact absurd this h.nsd
  · exact ⟨t, ht, fun x hx => by have := (h' x hx).2; tauto⟩

include hM hAD hDC in
/-- **Inseparable pairs.** -/
theorem insep {c : M} (hc : c ∈ (ω : M) ^ finSeq (ω : M))
    (hci : ∀ s ∈ finSeq (ω : M), ∀ t ∈ finSeq (ω : M), c ‘ s = c ‘ t → s = t) {P₀ P₁ Q₀ Q₁ : M}
    (hP : ¬ KSep K P₀ P₁) (hP₀ : P₀ ⊆ (ω : M) ^ (ω : M)) (hP₁ : P₁ ⊆ (ω : M) ^ (ω : M))
    (hQ : ∀ x ∈ Q₀, x ∉ Q₁) (hQ₀ : WLE Q₀ A) (hQ₁ : WLE Q₁ A) : ∃ s ∈ (ω : M) ^ (ω : M),
      ∀ w ∈ (ω : M) ^ (ω : M), (w ∈ Q₀ → LI c s w ∈ P₀) ∧ (w ∈ Q₁ → LI c s w ∈ P₁) := by
  refine (hAD.pair_reduce hM hc hci P₀ P₁ Q₀ Q₁).resolve_right fun ⟨t, ht, h'⟩ => hP ?_
  have hLd : ℒₛₑₜ-function₁ (LII c t) := by clear * -; definability
  have hL : ContFn (LII c t) := ⟨fun x hx => LII_mem hc ht hx, fun p hp n hn =>
    ⟨succ n, ω_succ_closed hn, fun q hq hqp => by
      rw [LII_digit (LII_mem hc ht hq) hn, LII_digit (LII_mem hc ht hp) hn, hqp]⟩⟩
  obtain ⟨C, hC⟩ := separation_exists ((ω : M) ^ (ω : M)) (fun x => LII c t x ∈ Q₁)
    (by clear * -; definability)
  have hCs : C ⊆ (ω : M) ^ (ω : M) := fun x hx => ((hC x).1 hx).1
  have hC' : ∀ x, x ∈ ((ω : M) ^ (ω : M)) \ C ↔ x ∈ (ω : M) ^ (ω : M) ∧ LII c t x ∈ Q₀ := fun x =>
      by
    rw [mem_sdiff_iff, hC]
    refine and_congr_right fun hx => ⟨fun h₁ => ?_, fun h₁ h₂ => hQ _ h₁ h₂.2⟩
    exact (h' x hx).1.resolve_right fun h₂ => h₁ ⟨hx, h₂⟩
  refine ⟨C, (h.mem_iff hM hAD hDC hCs).2 ⟨(hL.wle hLd hC).trans hQ₁, ?_⟩, hCs, fun x hx =>
    (hC x).2 ⟨hP₀ x hx, (h' x (hP₀ x hx)).2.1 hx⟩, fun x hx hxC => ?_⟩
  · have := ((hL.wle hLd hC').trans hQ₀).compl
    rwa [sdiff_sdiff_reals hCs] at this
  · exact hQ _ ((h' x (hP₁ x hx)).2.2 hx) ((hC x).1 hxC).2

/-- `Γ` has the separation property. -/
def _root_.ADPlus.SepProp (K : Set M) (A : M) : Prop :=
  ∀ X Y, WLE X A → WLE Y A → (∀ x ∈ X, x ∉ Y) → KSep K X Y

include hM hAD hDC in
/-- One of `Γ`, `Γ̌` has the separation property. -/
theorem sep_or : SepProp K A ∨ SepProp K (((ω : M) ^ (ω : M)) \ A) := by
  classical
  by_contra! hcon
  obtain ⟨h₁, h₂⟩ := hcon
  simp only [SepProp, not_forall] at h₁ h₂
  obtain ⟨A₀, A₁, hA₀, hA₁, hA, hAn⟩ := h₁
  obtain ⟨C₀, C₁, hC₀, hC₁, hC, hCn⟩ := h₂
  obtain ⟨c, hc, hci⟩ := exists_injection (M := M)
  obtain ⟨f, hf, hfs⟩ := h.insep hM hAD hDC hc hci hCn hC₀.subset hC₁.subset hA hA₀ hA₁
  -- the complements of the preimages of `C₀` and `C₁` under `LI c f`
  have hfm : ∀ x ∈ (ω : M) ^ (ω : M), LI c f x ∈ (ω : M) ^ (ω : M) := fun x hx => LI_mem hc hf hx
  have hfw : ∀ C, WLE C (((ω : M) ^ (ω : M)) \ A) → ∃ B, WLE B A ∧
      ∀ x, x ∈ B ↔ x ∈ (ω : M) ^ (ω : M) ∧ LI c f x ∉ C := fun C hC => by
    obtain ⟨B, hB⟩ := separation_exists ((ω : M) ^ (ω : M)) (fun x => LI c f x ∉ C)
      (by clear * -; definability)
    have hCA : WLE (((ω : M) ^ (ω : M)) \ C) A := by
      have := hC.compl; rwa [sdiff_sdiff_reals h.sub] at this
    refine ⟨B, (wle_of_function (LI c f) (by clear * -; definability) hfm (fun p hp n hn => ⟨n, hn,
      fun q hq hqp => by rw [LI_digit (hfm q hq) hn, LI_digit (hfm p hp) hn, hqp]⟩) fun x =>
          ?_).trans
        hCA, hB⟩
    rw [hB, mem_sdiff_iff]; exact and_congr_right fun hx => by simp [hfm x hx]
  obtain ⟨B₀, hB₀, hB₀'⟩ := hfw C₀ hC₀
  obtain ⟨B₁, hB₁, hB₁'⟩ := hfw C₁ hC₁
  have hA₀R := hA₀.subset; have hA₁R := hA₁.subset
  obtain ⟨s₀, hs₀, hs₀'⟩ := h.insep hM hAD hDC hc hci hAn hA₀R hA₁R (fun x h h' => hA x h' h)
      hA₁ hA₀
  obtain ⟨s₁, hs₁, hs₁'⟩ := h.insep hM hAD hDC hc hci hAn hA₀R hA₁R
    (fun x hx hx' => ((hB₀' x).1 hx').2 ((hfs x (hA₀R x hx)).1 hx)) hA₀ hB₀
  obtain ⟨s₂, hs₂, hs₂'⟩ := h.insep hM hAD hDC hc hci hAn hA₀R hA₁R
    (fun x hx hx' => ((hB₁' x).1 hx).2 ((hfs x (hA₁R x hx')).2 hx')) hB₁ hA₁
  obtain ⟨S, hS, hSr⟩ := exists_graph (X := (ω : M)) (Y := (ω : M) ^ (ω : M))
    (fun a => if a = 0 then s₀ else if a = 2 then s₂ else s₁) (by
      change ℒₛₑₜ-relation (fun y a : M => y = if a = 0 then s₀ else if a = 2 then s₂ else s₁)
      simp only [eq_ite_iff]; clear * -; definability) fun a _ => by
      split_ifs; exacts [hs₀, hs₂, hs₁]
  have hSv : ∀ a ∈ (ω : M), S ‘ a = if a = 0 then s₀ else if a = 2 then s₂ else s₁ := fun a ha =>
    value_eq hS ((hSr _ _).2 ⟨ha, rfl⟩)
  have h10 : (1 : M) ≠ 0 := FFL.FirstOrder.SetTheory.one_ne_zero
  have h2 : (2 : M) ∈ (ω : M) := ω_succ_closed one_mem_ω
  have e0 : S ‘ 0 = s₀ := by rw [hSv 0 zero_mem_ω]; simp
  have e1 : S ‘ 1 = s₁ := by rw [hSv 1 one_mem_ω]; simp [h10, two_ne_one'.symm]
  have e2 : S ‘ 2 = s₂ := by rw [hSv 2 h2]; simp [two_ne_zero']
  have hd₀ : ∀ x ∈ A₀, x ∈ B₁ := fun x hx => (hB₁' x).2 ⟨hA₀R x hx, fun h' =>
    hC _ ((hfs x (hA₀R x hx)).1 hx) h'⟩
  have hd₁ : ∀ x ∈ A₁, x ∈ B₀ := fun x hx => (hB₀' x).2 ⟨hA₁R x hx, fun h' =>
    hC _ h' ((hfs x (hA₁R x hx)).2 hx)⟩
  -- the coloring
  let Z : M → M → Prop := fun m x => (m = 0 ∧ x ∈ A₀) ∨ (m = 1 ∧ x ∈ A₁) ∨ (m ≠ 0 ∧ m ≠ 1 ∧
    x ∉ A₀ ∧ x ∉ A₁ ∧ ((m = 2 ∧ x ∈ B₀) ∨ (m ≠ 2 ∧ x ∈ B₁)))
  have z0 : ∀ x, Z 0 x ↔ x ∈ A₀ := fun x => by simp [Z, h10.symm]
  have z1 : ∀ x, Z 1 x ↔ x ∈ A₁ := fun x => by simp [Z, h10]
  have hfix : ∀ a, S ‘ a = s₁ ∨ S ‘ a = s₂ → ∀ x ∈ (ω : M) ^ (ω : M),
      (Z 0 x → Z 0 (LI c (S ‘ a) x)) ∧ (Z 1 x → Z 1 (LI c (S ‘ a) x)) := by
    intro a ha x hx
    rw [z0, z1, z0, z1]
    rcases ha with ha | ha <;> rw [ha]
    · exact ⟨(hs₁' x hx).1, fun h => (hs₁' x hx).2 (hd₁ x h)⟩
    · exact ⟨fun h => (hs₂' x hx).1 (hd₀ x h), (hs₂' x hx).2⟩
  have hswap : ∀ x ∈ (ω : M) ^ (ω : M),
      (Z 0 x → Z 1 (LI c (S ‘ 0) x)) ∧ (Z 1 x → Z 0 (LI c (S ‘ 0) x)) := fun x hx => by
    rw [z0, z1, z0, z1, e0]; exact ⟨(hs₀' x hx).2, (hs₀' x hx).1⟩
  have h3 : succ 2 ∈ (ω : M) := ω_succ_closed h2
  refine hAD.no_colored_contractions hM hDC hc hS Z ?_ (fun x hx => ?_) (fun x _ h₁ h₂ =>
    hA x ((z0 x).1 h₁) ((z1 x).1 h₂)) (fun a ha => ?_) ⟨0, zero_mem_ω, hswap⟩ fun m hm => ?_
  · unfold Z; clear * -
    refine .or (.and ?_ ?_) (.or (.and ?_ ?_) (.and ?_ (.and ?_ (.and ?_ (.and ?_
      (.or (.and ?_ ?_) (.and ?_ ?_))))))) <;> definability
  · by_cases hx0 : x ∈ A₀
    · exact ⟨0, zero_mem_ω, (z0 x).2 hx0⟩
    by_cases hx1 : x ∈ A₁
    · exact ⟨1, one_mem_ω, (z1 x).2 hx1⟩
    by_cases hxB : x ∈ B₀
    · exact ⟨2, h2, .inr (.inr ⟨two_ne_zero', two_ne_one', hx0, hx1, .inl ⟨rfl, hxB⟩⟩)⟩
    · have hxB₁ : x ∈ B₁ := by
        rw [hB₀'] at hxB
        have : LI c f x ∈ C₀ := by by_contra h'; exact hxB ⟨hx, h'⟩
        exact (hB₁' x).2 ⟨hx, hC _ this⟩
      have hne : succ (2 : M) ≠ 1 := fun h' => two_ne_zero' (succ_inj.1 h')
      exact ⟨succ 2, h3, .inr (.inr ⟨succ_ne_zero _, hne, hx0, hx1, .inr ⟨(ne_succ _).symm, hxB₁⟩⟩)⟩
  · by_cases ha0 : a = 0
    · subst ha0; exact .inr hswap
    · refine .inl (hfix a ?_)
      rw [hSv a ha]; split_ifs; exacts [.inr rfl, .inl rfl]
  · -- colors `0` and `2` are handled by the letters `1` and `1`, all others by `2`
    by_cases hm0 : m = 0
    · subst hm0; exact ⟨1, one_mem_ω, .inl fun x hx h' => (hfix 1 (.inl e1) x hx).1 h'⟩
    by_cases hm1 : m = 1
    · subst hm1; exact ⟨1, one_mem_ω, .inr fun x hx h' => (hfix 1 (.inl e1) x hx).2 h'⟩
    by_cases hm2 : m = 2
    · refine ⟨1, one_mem_ω, .inr fun x hx h' => (z1 _).2 ?_⟩
      rw [e1]
      rcases h' with ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, -, -, -, ⟨-, h'⟩ | ⟨h', -⟩⟩
      exacts [absurd h' hm0, absurd h' hm1, (hs₁' x hx).2 h', absurd hm2 h']
    · refine ⟨2, h2, .inl fun x hx h' => (z0 _).2 ?_⟩
      rw [e2]
      rcases h' with ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, -, -, -, ⟨h', -⟩ | ⟨-, h'⟩⟩
      exacts [absurd h' hm0, absurd h' hm1, absurd h' hm2, (hs₂' x hx).1 h']

end IsPt
end ADPlus
