import ADPlus.ConditionCodes

/-!
# Existence and uniform choice of decision codes

`exists_decisionCode` (from `AD` and countable choice for reals) and `exists_unifCode` (from
Uniformization); see `ConditionCodes.lean`. -/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

instance InDense.kdefinable {K : Set M} : KDef₅ K (InDense : M → M → M → M → M → Prop) := by
  have := one_kelem (K := K)
  unfold InDense; kdefinability

instance InTrue.kdefinable {K : Set M} : KDef₄ K (InTrue : M → M → M → M → Prop) := by
  have := one_kelem (K := K)
  unfold InTrue; kdefinability

instance InTrue.definable : ℒₛₑₜ-relation₄[M] InTrue := KDef.definable (K := (∅ : Set M))
    inferInstance

instance wGen.kdefinable {K : Set M} : KFun₃ K (wGen : M → M → M → M) := by
  have h1 := one_kelem (K := K)
  have h₁ : KDef₃ K (fun a j w : M => ∀ z, z ∈ a ↔ z ∈ (ω : M) ×ˢ (ω : M) ∧
      w ‘ (jp j 0 (jp j (kpair.π₁ z) (kpair.π₂ z))) = 1) := by kdefinability
  have h₂ : KFun₂ K (wRel : M → M → M) := by
    refine KDef.of_iff (Q := _) h₁ fun v => ?_
    simp only [mem_ext_iff (x := v 0), wRel, mem_sep_iff]
    exact Iff.rfl
  have h₃ : KDef₄ K (fun a j w r : M => ∀ z, z ∈ a ↔ z ∈ (ω : M) ×ˢ (ω : M) ∧ ∃ k ∈ (ω : M),
      w ‘ (jp j 1 (jp j ((acc (wRel j w) r) ‘ k) (jp j (kpair.π₁ z) (kpair.π₂ z)))) = 1) := by
    kdefinability
  refine KDef.of_iff (Q := _) h₃ fun v => ?_
  simp only [mem_ext_iff (x := v 0), mem_wGen_iff]
  exact Iff.rfl

instance DenseCode.kdefinable {K : Set M} : KDef₃ K (DenseCode : M → M → M → Prop) := by
  unfold DenseCode; kdefinability

instance MeetsAll.kdefinable {K : Set M} : KDef₄ K (MeetsAll : M → M → M → M → Prop) := by
  unfold MeetsAll; kdefinability

instance TrueAt.kdefinable {K : Set M} : KDef₄ K (TrueAt : M → M → M → M → Prop) := by
  unfold TrueAt; kdefinability

instance DecisionCode.kdefinable {K : Set M} : KDef₅ K (DecisionCode : M → M → M → M → M → Prop) :=
    by
  have h₁ : KDef₅ K (fun j c A w y : M => ∀ r ∈ (ω : M) ^ (ω : M), MeetsAll j c y r →
      (wGen j w r ∈ A ↔ TrueAt j c y r)) := by kdefinability
  have h₂ : KDef₅ K (fun j c _ _ y : M => y ∈ (ω : M) ^ (ω : M) ∧ DenseCode j c y ∧
      ¬ InTrue j c y ∅) := by
    kdefinability
  have : KDef₅ K (fun j c A w y : M => (y ∈ (ω : M) ^ (ω : M) ∧ DenseCode j c y ∧ ¬ InTrue j c y ∅)
      ∧
    ∀ r ∈ (ω : M) ^ (ω : M), MeetsAll j c y r → (wGen j w r ∈ A ↔ TrueAt j c y r)) := KDef.and h₂ h₁
  exact this.of_iff fun v => by simp only [DecisionCode, and_assoc]

lemma decisionCode_definable (j c A : M) : ℒₛₑₜ-relation (DecisionCode j c A) := by
  have h₁ : KElem (Set.univ : Set M) j := .of_mem trivial
  have h₂ : KElem (Set.univ : Set M) c := .of_mem trivial
  have h₃ : KElem (Set.univ : Set M) A := .of_mem trivial
  have : KDef₂ (Set.univ : Set M) (DecisionCode j c A) :=
    KDef₅.comp (P := DecisionCode) (KFun.const h₁) (KFun.const h₂) (KFun.const h₃)
        (KFun.projection 0) (KFun.projection 1)
  exact KDef.definable this

/-- A real that codes given sets of pairs and of finite sequences. -/
lemma exists_pair_code {j c : M} (hj : IsCoding j) (hc : c ∈ (ω : M) ^ finSeq (ω : M))
    (hci : ∀ s ∈ finSeq (ω : M), ∀ t ∈ finSeq (ω : M), c ‘ s = c ‘ t → s = t) (D T : M) :
    ∃ y ∈ (ω : M) ^ (ω : M), (∀ n ∈ (ω : M), ∀ d ∈ finSeq (ω : M), InDense j c y n d ↔ ⟨n, d⟩ₖ ∈ D)
        ∧
      ∀ d ∈ finSeq (ω : M), InTrue j c y d ↔ d ∈ T := by
  obtain ⟨S₀, hS₀⟩ := separation_exists (ω : M) (fun a => ∃ n ∈ (ω : M), ∃ d ∈ finSeq (ω : M),
    a = jp j n (c ‘ d) ∧ ⟨n, d⟩ₖ ∈ D) (by clear * -; definability)
  obtain ⟨S₁, hS₁⟩ := separation_exists (ω : M) (fun a => ∃ d ∈ finSeq (ω : M), a = c ‘ d ∧ d ∈ T)
    (by clear * -; definability)
  have h₀ := charReal_mem S₀
  have h₁ := charReal_mem S₁
  refine ⟨rpair j (charReal S₀) (charReal S₁), rpair_mem hj h₀ h₁, fun n hn d hd => ?_, fun d hd =>
      ?_⟩
  · have hcd := value_mem hc hd
    rw [InDense, nth_rpair₀ hj h₀ h₁, charReal_value_iff (jp_mem hj hn hcd), hS₀]
    constructor
    · rintro ⟨-, n', hn', d', hd', e, h'⟩
      obtain ⟨rfl, e'⟩ := jp_inj hj hn hn' hcd (value_mem hc hd') e
      obtain rfl := hci _ hd _ hd' e'
      exact h'
    · exact fun h' => ⟨jp_mem hj hn hcd, n, hn, d, hd, rfl, h'⟩
  · have hcd := value_mem hc hd
    rw [InTrue, nth_rpair₁ hj h₀ h₁, charReal_value_iff hcd, hS₁]
    constructor
    · rintro ⟨-, d', hd', e, h'⟩
      obtain rfl := hci _ hd _ hd' e
      exact h'
    · exact fun h' => ⟨hcd, d, hd, rfl, h'⟩

/-- Every real has a decision code. -/
theorem exists_decisionCode (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) {j c : M} (hj : IsCoding j)
    (hc : c ∈ (ω : M) ^ finSeq (ω : M))
    (hci : ∀ s ∈ finSeq (ω : M), ∀ t ∈ finSeq (ω : M), c ‘ s = c ‘ t → s = t) (A w : M) :
    ∃ y, DecisionCode j c A w y := by
  obtain ⟨B, hB⟩ := separation_exists ((ω : M) ^ (ω : M)) (fun r => wGen j w r ∈ A)
      (by clear * -; definability)
  obtain ⟨C, hC⟩ := separation_exists ((ω : M) ^ (ω : M)) (fun r => Decides ω B r)
      (by clear * -; definability)
  obtain ⟨D, hD₁, hD₂⟩ : ComOn ω ∅ C := hAD.comOn_decides hM hDC isAlphabet_omega B fun r hr h =>
      (hC r).2 ⟨hr, h⟩
  obtain ⟨T, hT⟩ := separation_exists (finSeq (ω : M)) (fun d => d ≠ ∅ ∧ ComOn ω d B)
      (by clear * -; definability)
  obtain ⟨y, hy, hyD, hyT⟩ := exists_pair_code hj hc hci D T
  have hem : ∀ q : M, ∅ ⊆ q := fun q z hz => absurd hz not_mem_empty
  refine ⟨y, hy, fun n hn q hq => ?_, fun h => ?_, fun r hr h => ?_⟩
  · obtain ⟨d, hd, hqd, hdD⟩ := hD₁ n hn q hq (hem q)
    exact ⟨d, hd, hqd, (hyD n hn d hd).2 hdD⟩
  · exact ((hT _).1 ((hyT _ (empty_mem_finSeq _)).1 h)).2.1 rfl
  · have hdec : r ∈ B ↔ _ := ((hC r).1 (hD₂ r hr (hem r) fun n hn => by
      obtain ⟨d, hd, hdr, h'⟩ := h n hn
      exact ⟨d, hd, hdr, (hyD n hn d hd).1 h'⟩)).2
    have hrB : r ∈ B ↔ wGen j w r ∈ A := by rw [hB]; exact ⟨fun h => h.2, fun h => ⟨hr, h⟩⟩
    rw [← hrB, hdec]
    constructor
    · rintro ⟨d, hd, hdr, h'⟩
      by_cases hde : d = ∅
      · have h1 := ω_succ_closed (zero_mem_ω (V := M))
        have hr1 := restrict_mem_finSeq hr h1
        refine ⟨r ↾ (succ 0), hr1, restrict_subset _ _,
            (hyT _ hr1).2 ((hT _).2 ⟨hr1, fun h0 => ?_, ?_⟩)⟩
        · have := domain_restrict_of_play hr h1
          rw [h0, domain_empty] at this
          exact succ_ne_zero (0 : M) this.symm
        · rw [hde] at h'; exact h'.mono_left (hem _)
      · exact ⟨d, hd, hdr, (hyT d hd).2 ((hT d).2 ⟨hd, hde, h'⟩)⟩
    · rintro ⟨d, hd, hdr, h'⟩
      exact ⟨d, hd, hdr, ((hT d).1 ((hyT d hd).1 h')).2.2⟩

/-- **Uniform choice of decision codes**, by Uniformization. -/
theorem exists_unifCode (hM : M ⊨ ZF) (hAD : AD M) (hU : Uniformization M) {j c : M}
    (hj : IsCoding j)
    (hc : c ∈ (ω : M) ^ finSeq (ω : M))
    (hci : ∀ s ∈ finSeq (ω : M), ∀ t ∈ finSeq (ω : M), c ‘ s = c ‘ t → s = t) (A : M) :
    ∃ f : M, ∀ w ∈ (ω : M) ^ (ω : M), DecisionCode j c A w (f ‘ w) := by
  have hd := decisionCode_definable j c A
  obtain ⟨E, hE⟩ := separation_exists (((ω : M) ^ (ω : M)) ×ˢ ((ω : M) ^ (ω : M)))
    (fun z => DecisionCode j c A (kpair.π₁ z) (kpair.π₂ z)) (by clear * - hd; definability)
  obtain ⟨D, f, hD, hf, hfE⟩ := hU _ E (isReals_iff.2 rfl)
  have hf := isFunc_iff.1 hf
  refine ⟨f, fun w hw => ?_⟩
  obtain ⟨y, hy⟩ := exists_decisionCode hM hAD (hU.dcReal hM) hj hc hci A w
  have hwD : w ∈ D := (hD w).2 ⟨hw, y, hy.1, app_iff.2 ((hE _).2 ⟨kpair_mem_iff.2 ⟨hw, hy.1⟩,
      by simpa using hy⟩)⟩
  have := (hE _).1 (app_iff.1 (hfE _ _ (app_iff.2 (kpair_value_mem hf hwD))))
  simpa using this.2

end ADPlus
