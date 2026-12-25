import ADPlus.GenericReal

/-!
# Decoding

`chr F B x` is the characteristic function of the trace of `B` at the real `x`. `decSet w n y a`,
where `w = ⟨j, ⟨c, F⟩⟩`, is a set of finite sequences that is computed from the reals `y` and `a`.
For cofinally many `y` all sets `{s : y ∈ V(s)}`, where `V` is a family, are among the sets
`decSet w n y (chr F B y)`, `n ∈ ω` (`GoodPt`, `exists_good`).
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

instance rev.kdefinable' {K : Set M} : KFun₃ K (rev : M → M → M → M) := by
  unfold rev; kdefinability

/-! ### The trace as a real -/

/-- The characteristic function of the trace of `B` at `x`. -/
noncomputable def chr (F B x : M) : M := {z ∈ (ω : M) ×ˢ (ω : M) ;
  (rev F (kpair.π₁ z) x ∈ B ∧ kpair.π₂ z = 1) ∨ (rev F (kpair.π₁ z) x ∉ B ∧ kpair.π₂ z = 0)}

lemma kpair_mem_chr {F B x e v : M} : ⟨e, v⟩ₖ ∈ chr F B x ↔ (e ∈ (ω : M) ∧ v ∈ (ω : M)) ∧
    ((rev F e x ∈ B ∧ v = 1) ∨ (rev F e x ∉ B ∧ v = 0)) := by
  rw [chr, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]

instance chr.kdefinable {K : Set M} : KFun₃ K (chr : M → M → M → M) := by
  have : KDef₄ K (fun a F B x : M => ∀ z, z ∈ a ↔ z ∈ (ω : M) ×ˢ (ω : M) ∧
    ((rev F (kpair.π₁ z) x ∈ B ∧ kpair.π₂ z = 1) ∨
      (rev F (kpair.π₁ z) x ∉ B ∧ kpair.π₂ z = 0))) := by kdefinability
  refine KDef.of_iff (Q := _) this fun v => ?_
  simp only [mem_ext_iff (x := v 0), chr, mem_sep_iff]
  exact Iff.rfl

lemma one_ne_zero' : (1 : M) ≠ 0 := one_eq_succ_zero (M := M) ▸ succ_ne_zero 0

lemma chr_mem (F B x : M) : chr F B x ∈ (ω : M) ^ (ω : M) := by
  refine mem_function.intro (fun z hz => (mem_sep_iff.1 hz).1) fun e he => ?_
  by_cases h : rev F e x ∈ B
  · refine ⟨1, kpair_mem_chr.2 ⟨⟨he, one_mem_ω⟩, .inl ⟨h, rfl⟩⟩, fun y hy => ?_⟩
    rcases (kpair_mem_chr.1 hy).2 with h' | h'
    exacts [h'.2, absurd h h'.1]
  · refine ⟨0, kpair_mem_chr.2 ⟨⟨he, zero_mem_ω⟩, .inr ⟨h, rfl⟩⟩, fun y hy => ?_⟩
    rcases (kpair_mem_chr.1 hy).2 with h' | h'
    exacts [absurd h'.1 h, h'.2]

/-- The characteristic function is determined by these conditions. -/
lemma chr_iff {F B x a : M} (ha : a ∈ (ω : M) ^ (ω : M)) : a = chr F B x ↔ ∀ e ∈ (ω : M),
    (a ‘ e = 1 ∨ a ‘ e = 0) ∧ (a ‘ e = 1 ↔ rev F e x ∈ B) := by
  have hval : ∀ e ∈ (ω : M), ((chr F B x) ‘ e = 1 ∨ (chr F B x) ‘ e = 0) ∧
      ((chr F B x) ‘ e = 1 ↔ rev F e x ∈ B) := fun e he => by
    rcases (kpair_mem_chr.1 (kpair_value_mem (chr_mem F B x) he)).2 with h | h
    · exact ⟨.inl h.2, iff_of_true h.2 h.1⟩
    · exact ⟨.inr h.2, iff_of_false (fun h' => one_ne_zero' (h'.symm.trans h.2)) h.1⟩
  constructor
  · rintro rfl; exact hval
  · intro h
    refine play_ext ha (chr_mem F B x) fun e he => ?_
    obtain ⟨h₁, h₂⟩ := h e he
    obtain ⟨h₃, h₄⟩ := hval e he
    by_cases hB : rev F e x ∈ B
    · rw [h₂.2 hB, h₄.2 hB]
    · rw [h₁.resolve_left fun h => hB (h₂.1 h), h₃.resolve_left fun h => hB (h₄.1 h)]

lemma trace_of_chr {F B x p : M} (h : chr F B x ∈ OD p) : trace F B x ∈ OD p := by
  obtain ⟨T, hT, hTm⟩ := (OD.isDefClosed p).sep_mem (A := (ω : M))
    (P := fun e => (chr F B x) ‘ e = 1) (by
      have : KElem (OD p) (chr F B x) := .of_mem h
      generalize chr F B x = a at this ⊢; clear * - this; kdefinability) (OD.omega p)
  have : trace F B x = T := by
    ext e
    rw [mem_trace_iff, hTm]
    exact and_congr_right fun he => (((chr_iff (chr_mem F B x)).1 rfl e he).2).symm
  rw [this]; exact hT

/-! ### The trace at `x` from the trace at `x ⊕ g` -/

/-- An index of the function `y ↦ F_e(y₀)`. -/
def RedIdx (F j e k : M) : Prop := k ∈ (ω : M) ∧
  ∀ y ∈ (ω : M) ^ (ω : M), rev F k y = rev F e (nth j y 0)

instance RedIdx.kdefinable {K : Set M} : KDef₄ K (RedIdx : M → M → M → M → Prop) := by
  unfold RedIdx; kdefinability

noncomputable def redIdx (F j e : M) : M := the fun k => RedIdx F j e k ∧ ∀ l ∈ k, ¬ RedIdx F j e l

instance redIdx.kdefinable {K : Set M} : KFun₃ K (redIdx : M → M → M → M) :=
  KFun.the (P := fun v k => RedIdx (v 0) (v 1) (v 2) k ∧ ∀ l ∈ k, ¬ RedIdx (v 0) (v 1) (v 2) l)
    (by kdefinability)

instance redIdx.definable : ℒₛₑₜ-function₃[M] redIdx := KDef.definable (K := (∅ : Set M))
    inferInstance

noncomputable def redReal (F j a : M) : M := {z ∈ (ω : M) ×ˢ (ω : M) ;
  kpair.π₂ z = a ‘ (redIdx F j (kpair.π₁ z))}

lemma mem_redReal_iff {F j a z : M} : z ∈ redReal F j a ↔ z ∈ (ω : M) ×ˢ (ω : M) ∧
    kpair.π₂ z = a ‘ (redIdx F j (kpair.π₁ z)) := by rw [redReal, mem_sep_iff]

instance redReal.kdefinable {K : Set M} : KFun₃ K (redReal : M → M → M → M) := by
  have : KDef₄ K (fun b F j a : M => ∀ z, z ∈ b ↔ z ∈ (ω : M) ×ˢ (ω : M) ∧
    kpair.π₂ z = a ‘ (redIdx F j (kpair.π₁ z))) := by kdefinability
  refine KDef.of_iff (Q := _) this fun v => ?_
  simp only [mem_ext_iff (x := v 0), mem_redReal_iff]
  exact Iff.rfl

lemma IsDegSys.redReal_chr {j c F B x g : M} (h : IsDegSys j c F) (hx : x ∈ (ω : M) ^ (ω : M))
    (hg : g ∈ (ω : M) ^ (ω : M)) : redReal F j (chr F B (rpair j x g)) = chr F B x := by
  have hy := rpair_mem h.coding hx hg
  have hidx : ∀ e ∈ (ω : M), RedIdx F j e (redIdx F j e) := fun e he => by
    obtain ⟨i, hi, hid⟩ := h.id
    obtain ⟨d, hd, hd'⟩ := h.nth i hi 0 zero_mem_ω
    obtain ⟨k, hk, hk'⟩ := h.comp e he d hd
    have hex : RedIdx F j e k := ⟨hk, fun y hy => by rw [hk' y hy, hd' y hy, hid y hy]⟩
    obtain ⟨m, ⟨-, h₁, h₂⟩, hu⟩ := exists_least_ordinal (RedIdx F j e) (by
      have : ℒₛₑₜ-relation₄[M] RedIdx := KDef.definable (K := (∅ : Set M)) inferInstance
      clear * - this; definability) ⟨k, IsOrdinal.nat hk, hex⟩
    have : redIdx F j e = m := the_eq ⟨h₁, h₂⟩ fun z hz => hu z ⟨IsOrdinal.nat hz.1.1, hz⟩
    rw [this]; exact h₁
  have hred : redReal F j (chr F B (rpair j x g)) ∈ (ω : M) ^ (ω : M) := by
    refine mem_function.intro (fun z hz => (mem_redReal_iff.1 hz).1) fun e he => ?_
    refine ⟨(chr F B (rpair j x g)) ‘ (redIdx F j e), mem_redReal_iff.2
      ⟨kpair_mem_iff.2 ⟨he, value_mem (chr_mem _ _ _) (hidx e he).1⟩, by simp⟩, fun y hy => ?_⟩
    simpa using (mem_redReal_iff.1 hy).2
  rw [chr_iff hred]
  intro e he
  have hv : (redReal F j (chr F B (rpair j x g))) ‘ e =
      (chr F B (rpair j x g)) ‘ (redIdx F j e) := by
    simpa using (mem_redReal_iff.1 (kpair_value_mem hred he)).2
  obtain ⟨h₁, h₂⟩ := (chr_iff (chr_mem F B (rpair j x g))).1 rfl _ (hidx e he).1
  rw [hv]
  exact ⟨h₁, by rw [h₂, (hidx e he).2 _ hy, nth_rpair₀ h.coding hx hg]⟩

/-! ### Decoding -/

/-- The code of the triple `(n, s, t)`. -/
noncomputable def cd₃ (w n q : M) : M := ((kpair.π₁ w) ‘ n) ‘
  (((kpair.π₁ w) ‘ ((kpair.π₁ (kpair.π₂ w)) ‘ (kpair.π₁ q))) ‘
    ((kpair.π₁ (kpair.π₂ w)) ‘ (kpair.π₂ q)))

instance cd₃.kdefinable {K : Set M} : KFun₃ K (cd₃ : M → M → M → M) := by
  unfold cd₃; kdefinability

lemma cd₃_mem {j c F n s t : M} (hj : IsCoding j) (hc : c ∈ (ω : M) ^ finSeq (ω : M))
    (hn : n ∈ (ω : M)) (hs : s ∈ finSeq (ω : M)) (ht : t ∈ finSeq (ω : M)) :
    cd₃ ⟨j, ⟨c, F⟩ₖ⟩ₖ n ⟨s, t⟩ₖ ∈ (ω : M) := by
  simp only [cd₃, kpair.π₁_kpair, kpair.π₂_kpair]
  exact value_mem (value_mem hj.1 hn) (value_mem (value_mem hj.1 (value_mem hc hs))
    (value_mem hc ht))

lemma cd₃_inj {j c F n s t n' s' t' : M} (hj : IsCoding j) (hc : c ∈ (ω : M) ^ finSeq (ω : M))
    (hci : ∀ s ∈ finSeq (ω : M), ∀ t ∈ finSeq (ω : M), c ‘ s = c ‘ t → s = t)
    (hn : n ∈ (ω : M)) (hs : s ∈ finSeq (ω : M)) (ht : t ∈ finSeq (ω : M))
    (hn' : n' ∈ (ω : M)) (hs' : s' ∈ finSeq (ω : M)) (ht' : t' ∈ finSeq (ω : M))
    (h : cd₃ ⟨j, ⟨c, F⟩ₖ⟩ₖ n ⟨s, t⟩ₖ = cd₃ ⟨j, ⟨c, F⟩ₖ⟩ₖ n' ⟨s', t'⟩ₖ) :
    n = n' ∧ s = s' ∧ t = t' := by
  simp only [cd₃, kpair.π₁_kpair, kpair.π₂_kpair] at h
  have a₁ := value_mem hc hs; have a₂ := value_mem hc ht
  have a₃ := value_mem hc hs'; have a₄ := value_mem hc ht'
  obtain ⟨h₁, h₂⟩ := hj.2 _ hn _ hn' _ (value_mem (value_mem hj.1 a₁) a₂) _
    (value_mem (value_mem hj.1 a₃) a₄) h
  obtain ⟨h₃, h₄⟩ := hj.2 _ a₁ _ a₃ _ a₂ _ a₄ h₂
  exact ⟨h₁, hci _ hs _ hs' h₃, hci _ ht _ ht' h₄⟩

/-- `s` belongs to the `n`-th set that is decoded from `y` and `a`. -/
def InDec (w q s : M) : Prop := ∃ l ∈ (ω : M), ∀ k ∈ (ω : M), l ⊆ k →
  (nth (kpair.π₁ w) (kpair.π₁ (kpair.π₂ q)) 1) ‘
    (cd₃ w (kpair.π₁ q) ⟨s, (nth (kpair.π₁ w) (kpair.π₁ (kpair.π₂ q)) 1) ↾ k⟩ₖ) ∈
      pat (kpair.π₁ (kpair.π₂ w)) (redReal (kpair.π₂ (kpair.π₂ w)) (kpair.π₁ w)
        (kpair.π₂ (kpair.π₂ q)))

instance InDec.kdefinable {K : Set M} : KDef₃ K (InDec : M → M → M → Prop) := by
  have h₁ : KFun₂ K (fun w q : M => nth (kpair.π₁ w) (kpair.π₁ (kpair.π₂ q)) 1) := by kdefinability
  have h₂ : KFun₂ K (fun w q : M => pat (kpair.π₁ (kpair.π₂ w)) (redReal (kpair.π₂ (kpair.π₂ w))
    (kpair.π₁ w) (kpair.π₂ (kpair.π₂ q)))) := by kdefinability
  have : ∀ P Q : M → M → M, KFun₂ K P → KFun₂ K Q → KDef₃ K (fun w q s => ∃ l ∈ (ω : M),
      ∀ k ∈ (ω : M), l ⊆ k → (P w q) ‘ (cd₃ w (kpair.π₁ q) ⟨s, (P w q) ↾ k⟩ₖ) ∈ Q w q) := by
    intro P Q hP hQ; kdefinability
  exact this _ _ h₁ h₂

instance InDec.definable : ℒₛₑₜ-relation₃[M] InDec := KDef.definable (K := (∅ : Set M))
    inferInstance

/-- The `n`-th set decoded from `y` and `a`. -/
noncomputable def decSet (w n y a : M) : M := {s ∈ finSeq (ω : M) ; InDec w ⟨n, ⟨y, a⟩ₖ⟩ₖ s}

lemma mem_decSet_iff {w n y a s : M} : s ∈ decSet w n y a ↔ s ∈ finSeq (ω : M) ∧
    InDec w ⟨n, ⟨y, a⟩ₖ⟩ₖ s := by rw [decSet, mem_sep_iff]

instance decSet.kdefinable {K : Set M} : KFun₄ K (decSet : M → M → M → M → M) := by
  have : KDef₅ K (fun b w n y a : M => ∀ s, s ∈ b ↔ s ∈ finSeq (ω : M) ∧
    InDec w ⟨n, ⟨y, a⟩ₖ⟩ₖ s) := by kdefinability
  refine KDef.of_iff (Q := _) this fun v => ?_
  simp only [mem_ext_iff (x := v 0), mem_decSet_iff]
  exact Iff.rfl

/-- All sets `{s : y ∈ V(s)}`, where `V` is a family, are decoded from `y` and the trace of `B`. -/
def GoodPt (q w F B y : M) : Prop := ∀ V, IsFam q V → ∃ n ∈ (ω : M), ∀ s ∈ finSeq (ω : M),
  y ∈ V ‘ s ↔ s ∈ decSet w n y (chr F B y)

theorem IsDegSys.exists_good {j c F q B : M} (h : IsDegSys j c F) (hM : M ⊨ ZF) (hAD : AD M)
    (hDC : DCReal M) (hj : j ∈ OD q) (hc : c ∈ OD q) (hF : F ∈ OD q) (hB : B ⊆ (ω : M) ^ (ω : M))
    (hBq : B ∉ RealOD q) :
    Cofinal F fun y => GoodPt q ⟨j, ⟨c, F⟩ₖ⟩ₖ F B y := by
  intro r hr
  obtain ⟨r', hr', hcone⟩ := h.trace_not_mem hM hAD hDC hF hc hB hBq
  obtain ⟨x, hx, hrx, hz⟩ : ∃ x ∈ (ω : M) ^ (ω : M), RLe F r x ∧ chr F B x ∉ OD (⟨q, x⟩ₖ : M) := by
    have hle := h.le_rpair hr hr'
    have hx := rpair_mem h.coding hr hr'
    exact ⟨_, hx, hle.1, fun h' => hcone _ hx hle.2 (trace_of_chr h')⟩
  obtain ⟨hqp, hxp⟩ := of_kpair_OD (self_mem_OD (⟨q, x⟩ₖ : M))
  generalize (⟨q, x⟩ₖ : M) = p at hz hqp hxp
  have hjp := OD.subset_of_mem hqp hj
  have hcp := OD.subset_of_mem hqp hc
  have hK := OD.isDefClosed p
  obtain ⟨U, hU, hsplit⟩ := exists_split_isUF h.seq h.inj hcp
  have hS := OD.seqs p
  obtain ⟨e, he⟩ := h.exists_enum_OD hM hAD hDC (hK.prod_mem hS hS)
    (exists_isEnum_prod exists_enumeration exists_enumeration)
    ⟨_, kpair_mem_iff.2 ⟨empty_mem_finSeq _, empty_mem_finSeq _⟩⟩ (fun _ => True)
    (KDef.const True) ⟨∅, hK.empty_mem, by simp, trivial⟩
  -- the real `g` codes the enumeration `e`
  obtain ⟨D, hD⟩ := separation_exists (ω : M) (fun m => ∃ n ∈ (ω : M), ∃ z ∈ finSeq (ω : M) ×ˢ
    finSeq (ω : M), m = cd₃ ⟨j, ⟨c, F⟩ₖ⟩ₖ n z ∧ z ∈ e ‘ n) (by
      have : ℒₛₑₜ-function₃[M] cd₃ := KDef.definable (K := (∅ : Set M)) inferInstance
      clear * - this; definability)
  obtain ⟨g, hg, hgD⟩ := h.exists_gen hM hAD hDC hU (fun a ha => hsplit a ha _ (chr_mem F B x) hz) D
  have hy := rpair_mem h.coding hx hg.1
  have hle' := h.le_rpair hx hg.1
  refine ⟨_, hy, h.trans hy hrx hle'.1, fun V hV => ?_⟩
  obtain ⟨f, hf, hfs⟩ := OD.choice hS (fun s T => TruthSat p U j x (V ‘ s) T) (by
      have h₁ := TruthSat.kdef (K := OD p) (.of_mem (self_mem_OD p)) (.of_mem hU.mem) (.of_mem hjp)
        (.of_mem hxp)
      have h₂ : KElem (OD p) V := .of_mem (OD.subset_of_mem hqp hV.1)
      clear * - h₁ h₂; kdefinability) fun s hs => by
    obtain ⟨T, hT⟩ := exists_truthSat hU h.coding hqp hjp hxp hx _ (hV.2 s hs)
    exact ⟨T, hT.1.1, hT⟩
  obtain ⟨ν, hν, hνm⟩ := hK.sep_mem (A := finSeq (ω : M) ×ˢ finSeq (ω : M))
    (P := fun z => kpair.π₂ z ∈ f ‘ (kpair.π₁ z)) (by
      have : KElem (OD p) f := .of_mem hf
      clear * - this; kdefinability) (hK.prod_mem hS hS)
  obtain ⟨n, hn, hnν⟩ := (he ν).2 ⟨hν, fun z hz => ((hνm z).1 hz).1, trivial⟩
  refine ⟨n, hn, fun s hs => ?_⟩
  rw [(hfs s hs).2.2 g hg, mem_decSet_iff, and_iff_right hs, InDec]
  simp only [kpair.π₁_kpair, kpair.π₂_kpair, h.redReal_chr hx hg.1, nth_rpair₁ h.coding hx hg.1]
  refine exists_congr fun l => and_congr_right fun hl => forall₃_congr fun k hk _ => ?_
  have hgk := restrict_mem_finSeq hg.1 hk
  rw [hgD _ (cd₃_mem h.coding h.seq hn hs hgk), hD]
  constructor
  · intro h'
    refine ⟨cd₃_mem h.coding h.seq hn hs hgk, n, hn, _, kpair_mem_iff.2 ⟨hs, hgk⟩, rfl, ?_⟩
    rw [hnν, hνm]; exact ⟨kpair_mem_iff.2 ⟨hs, hgk⟩, by simpa using h'⟩
  · rintro ⟨-, n', hn', z, hz, hcd, hzn⟩
    obtain ⟨s', hs', t', ht', rfl⟩ := mem_prod_iff.1 hz
    obtain ⟨rfl, rfl, rfl⟩ := cd₃_inj h.coding h.seq h.inj hn hs hgk hn' hs' ht' hcd
    rw [hnν, hνm] at hzn
    simpa using hzn.2

end ADPlus
