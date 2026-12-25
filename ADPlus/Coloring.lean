import ADPlus.RealCategory

/-!
# The coloring lemma

Letters act on infinite sequences by prefixing. There is no
coloring of `ω ^ ω` by natural numbers in which every letter fixes or exchanges the colors `0` and
`1`, some letter exchanges them, and every color is sent to `0` or to `1` by some letter
(`AD.coloring_fun`, `coloring_core`). -/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Prefixing a letter, for finite and infinite sequences -/

/-- The sequence `x`, finite or infinite, with the letter `a` prefixed. -/
noncomputable def cons (a x : M) : M :=
  {z ∈ (ω : M) ×ˢ (ω : M) ; z = ⟨0, a⟩ₖ ∨ ∃ k y, ⟨k, y⟩ₖ ∈ x ∧ z = ⟨succ k, y⟩ₖ}
/-- The sequence `x` without its first letter. -/
noncomputable def tl (x : M) : M := {z ∈ (ω : M) ×ˢ (ω : M) ; ∃ k y, ⟨succ k, y⟩ₖ ∈ x ∧ z = ⟨k, y⟩ₖ}

lemma mem_cons_iff {a x z : M} : z ∈ cons a x ↔ z ∈ (ω : M) ×ˢ (ω : M) ∧
    (z = ⟨0, a⟩ₖ ∨ ∃ k y, ⟨k, y⟩ₖ ∈ x ∧ z = ⟨succ k, y⟩ₖ) := by simp only [cons, mem_sep_iff]
lemma mem_tl_iff {x z : M} : z ∈ tl x ↔ z ∈ (ω : M) ×ˢ (ω : M) ∧
    ∃ k y, ⟨succ k, y⟩ₖ ∈ x ∧ z = ⟨k, y⟩ₖ := by simp only [tl, mem_sep_iff]

instance cons_kdefinable {K : Set M} : KFun₂ K (cons : M → M → M) := by
  refine KFun.of_mem ?_
  have : KDef₃ K fun z a x : M => z ∈ (ω : M) ×ˢ (ω : M) ∧
    (z = ⟨0, a⟩ₖ ∨ ∃ k y, ⟨k, y⟩ₖ ∈ x ∧ z = ⟨succ k, y⟩ₖ) := by kdefinability
  exact this.of_iff fun v => mem_cons_iff
instance tl_kdefinable {K : Set M} : KFun₁ K (tl : M → M) := by
  refine KFun.of_mem ?_
  have : KDef₂ K fun z x : M => z ∈ (ω : M) ×ˢ (ω : M) ∧
    ∃ k y, ⟨succ k, y⟩ₖ ∈ x ∧ z = ⟨k, y⟩ₖ := by kdefinability
  exact this.of_iff fun v => mem_tl_iff
instance cons_definable : ℒₛₑₜ-function₂[M] cons := KDef.definable (K := (∅ : Set M)) inferInstance
instance tl_definable : ℒₛₑₜ-function₁[M] tl := KDef.definable (K := (∅ : Set M)) inferInstance

lemma cons_mono {a x y : M} (h : x ⊆ y) : cons a x ⊆ cons a y := fun z hz => by
  obtain ⟨h₁, h₂⟩ := mem_cons_iff.1 hz
  exact mem_cons_iff.2 ⟨h₁, h₂.imp_right fun ⟨k, y, h₃, h₄⟩ => ⟨k, y, h _ h₃, h₄⟩⟩
lemma tl_mono {x y : M} (h : x ⊆ y) : tl x ⊆ tl y := fun z hz => by
  obtain ⟨h₁, k, y, h₃, h₄⟩ := mem_tl_iff.1 hz
  exact mem_tl_iff.2 ⟨h₁, k, y, h _ h₃, h₄⟩

lemma tl_cons {a x : M} (hx : x ⊆ (ω : M) ×ˢ (ω : M)) : tl (cons a x) = x := by
  ext z
  rw [mem_tl_iff]
  constructor
  · rintro ⟨-, k, y, h, rfl⟩
    rcases (mem_cons_iff.1 h).2 with h | ⟨k', y', h, h'⟩
    · exact absurd (kpair_iff.1 h).1 (succ_ne_zero k)
    · obtain ⟨h₁, rfl⟩ := kpair_iff.1 h'; rwa [succ_inj.1 h₁]
  · intro hz
    obtain ⟨k, hk, y, hy, rfl⟩ := mem_prod_iff.1 (hx z hz)
    exact ⟨hx _ hz, k, y, mem_cons_iff.2 ⟨kpair_mem_iff.2 ⟨ω_succ_closed hk, hy⟩,
        .inr ⟨k, y, hz, rfl⟩⟩, rfl⟩

lemma cons_tl {a x : M} (hx : x ⊆ (ω : M) ×ˢ (ω : M)) (hf : IsFunction x) (ha : ⟨0, a⟩ₖ ∈ x) :
    cons a (tl x) = x := by
  ext z
  rw [mem_cons_iff]
  constructor
  · rintro ⟨-, rfl | ⟨k, y, h, rfl⟩⟩
    · exact ha
    · obtain ⟨-, k', y', h, h'⟩ := mem_tl_iff.1 h
      obtain ⟨rfl, rfl⟩ := kpair_iff.1 h'; exact h
  · intro hz
    obtain ⟨k, hk, y, hy, rfl⟩ := mem_prod_iff.1 (hx z hz)
    refine ⟨hx _ hz, ?_⟩
    rcases zero_or_succ k hk with rfl | ⟨n, hn, rfl⟩
    · left; rw [IsFunction.unique hz ha]
    · exact .inr ⟨n, y, mem_tl_iff.2 ⟨kpair_mem_iff.2 ⟨hn, hy⟩, n, y, hz, rfl⟩, rfl⟩

lemma cons_real {a r : M} (ha : a ∈ (ω : M)) (hr : r ∈ (ω : M) ^ (ω : M)) :
    cons a r ∈ (ω : M) ^ (ω : M) ∧ (cons a r) ‘ 0 = a ∧ ∀ k ∈ (ω : M), (cons a r) ‘ (succ k)
        = r ‘ k := by
  obtain ⟨y, hy, hy0, hys⟩ := exists_cons ha hr
  have : cons a r = y := by
    have hsub := subset_prod_of_mem_function hy
    rw [← cons_tl hsub (IsFunction.of_mem hy) (hy0 ▸ kpair_value_mem hy zero_mem_ω)]
    congr 1
    ext z
    rw [mem_tl_iff]
    constructor
    · intro hz
      have hz' := subset_prod_of_mem_function hr z hz
      obtain ⟨k, hk, m, hm, rfl⟩ := mem_prod_iff.1 hz'
      refine ⟨hz', k, m, ?_, rfl⟩
      rw [← value_eq hr hz, ← hys k hk]; exact kpair_value_mem hy (ω_succ_closed hk)
    · rintro ⟨hz, k, m, h, rfl⟩
      have hk := (kpair_mem_iff.1 hz).1
      rw [← value_eq hy h, hys k hk]; exact kpair_value_mem hr hk
  exact this ▸ ⟨hy, hy0, hys⟩

lemma tl_real {r : M} (hr : r ∈ (ω : M) ^ (ω : M)) : tl r ∈ (ω : M) ^ (ω : M) ∧ cons (r ‘ 0) (tl r)
    = r := by
  have h := cons_tl (subset_prod_of_mem_function hr) (IsFunction.of_mem hr)
      (kpair_value_mem hr zero_mem_ω)
  refine ⟨mem_function.intro (fun z hz => (mem_tl_iff.1 hz).1) fun k hk => ?_, h⟩
  have hk' := ω_succ_closed hk
  refine ⟨r ‘ (succ k), mem_tl_iff.2 ⟨kpair_mem_iff.2 ⟨hk, value_mem hr hk'⟩, k, _,
    kpair_value_mem hr hk', rfl⟩, fun y hy => ?_⟩
  obtain ⟨-, k', y', h₁, h₂⟩ := mem_tl_iff.1 hy
  obtain ⟨rfl, rfl⟩ := kpair_iff.1 h₂
  exact (value_eq hr h₁).symm

lemma tl_fs {n p : M} (hn : n ∈ (ω : M)) (hp : p ∈ (ω : M) ^ succ n) :
    tl p ∈ (ω : M) ^ n ∧ cons (p ‘ 0) (tl p) = p := by
  have hs : p ⊆ (ω : M) ×ˢ (ω : M) := subset_trans (subset_prod_of_mem_function hp)
    (prod_subset_prod_of_subset (subset_omega_of_mem _ (ω_succ_closed hn)) (subset_refl _))
  have hno := IsOrdinal.nat hn
  have h0 : (0 : M) ∈ succ n := by
    have := IsOrdinal.nat (ω_succ_closed hn)
    exact IsOrdinal.empty_mem_iff_nonempty.2 ⟨n, mem_succ_self n⟩
  refine ⟨mem_function.intro (fun z hz => ?_) fun k hk => ?_,
    cons_tl hs (IsFunction.of_mem hp) (kpair_value_mem hp h0)⟩
  · obtain ⟨hz', k, y, h, rfl⟩ := mem_tl_iff.1 hz
    refine kpair_mem_iff.2 ⟨?_, (kpair_mem_iff.1 hz').2⟩
    have hk := (mem_of_mem_functions hp h).1
    have := IsOrdinal.nat (kpair_mem_iff.1 hz').1
    rcases mem_succ_iff.1 hk with h | h
    · exact h ▸ mem_succ_self k
    · exact hno.transitive _ h _ (mem_succ_self k)
  · have hk' := succ_mem_succ hno hk
    refine ⟨p ‘ (succ k), mem_tl_iff.2 ⟨kpair_mem_iff.2 ⟨subset_omega_of_mem _ hn k hk,
      value_mem hp hk'⟩, k, _, kpair_value_mem hp hk', rfl⟩, fun y hy => ?_⟩
    obtain ⟨-, k', y', h₁, h₂⟩ := mem_tl_iff.1 hy
    obtain ⟨rfl, rfl⟩ := kpair_iff.1 h₂
    exact (value_eq hp h₁).symm

lemma fs_sub {p : M} (hp : p ∈ finSeq (ω : M)) : p ⊆ (ω : M) ×ˢ (ω : M) :=
  subset_trans (subset_prod_of_mem_function (fs_dom hp).2)
    (prod_subset_prod_of_subset (subset_omega_of_mem _ (fs_dom hp).1) (subset_refl _))

lemma cons_fs {a p : M} (ha : a ∈ (ω : M)) (hp : p ∈ finSeq (ω : M)) : cons a p ∈ finSeq (ω : M) :=
    by
  obtain ⟨hd, hp'⟩ := fs_dom hp
  obtain ⟨r, hr, hpr⟩ := exists_real_above hp
  have hc := cons_real ha hr
  have hd' := ω_succ_closed hd
  have hdo := IsOrdinal.nat hd
  have : cons a p = (cons a r) ↾ (succ (domain p)) := by
    ext z
    constructor
    · intro hz
      refine mem_restrict_iff.2 ⟨cons_mono hpr z hz, ?_⟩
      rcases (mem_cons_iff.1 hz).2 with rfl | ⟨k, y, h, rfl⟩
      · have := IsOrdinal.nat hd'
        exact ⟨0, IsOrdinal.empty_mem_iff_nonempty.2 ⟨_, mem_succ_self _⟩, a, rfl⟩
      · exact ⟨_, succ_mem_succ hdo (mem_domain_of_kpair_mem h), y, rfl⟩
    · intro hz
      obtain ⟨hz, i, hi, y, rfl⟩ := mem_restrict_iff.1 hz
      obtain ⟨h₁, h₂⟩ := mem_cons_iff.1 hz
      refine mem_cons_iff.2 ⟨h₁, h₂.imp_right fun ⟨k, y', h, h'⟩ => ⟨k, y', ?_, h'⟩⟩
      obtain ⟨rfl, rfl⟩ := kpair_iff.1 h'
      have hk : k ∈ domain p := by
        rcases mem_succ_iff.1 hi with h | h
        · exact h ▸ mem_succ_self k
        · exact hdo.transitive _ h _ (mem_succ_self k)
      have := kpair_value_mem hp' hk
      rwa [IsFunction.unique (hf := IsFunction.of_mem hr) h (hpr _ this)]
  rw [this]; exact restrict_mem_finSeq hc.1 hd'

/-- **Shift.** -/
lemma Com.shift {a p B B' : M} (h : Com p B) (ha : a ∈ (ω : M)) (hp : p ∈ finSeq (ω : M))
    (hB : ∀ r ∈ (ω : M) ^ (ω : M), r ∈ B → cons a r ∈ B') : Com (cons a p) B' := by
  obtain ⟨D, h₁, h₂⟩ := h
  obtain ⟨D', hD'⟩ := separation_exists ((ω : M) ×ˢ finSeq (ω : M))
    (fun x => ⟨kpair.π₁ x, tl (kpair.π₂ x)⟩ₖ ∈ D ∧ tl (kpair.π₂ x) ∈ finSeq (ω : M))
    (by clear * -; definability)
  have hap := cons_fs ha hp
  have h0a : ⟨0, a⟩ₖ ∈ cons a p := mem_cons_iff.2 ⟨kpair_mem_iff.2 ⟨zero_mem_ω, ha⟩, .inl rfl⟩
  refine ⟨D', fun n hn q hq hpq => ?_, fun r hr hpr hrD => ?_⟩
  · obtain ⟨hd, hq'⟩ := fs_dom hq
    have h0q := hpq _ h0a
    obtain ⟨m, hm, hdm⟩ := (zero_or_succ _ hd).resolve_left fun h => by
      have := mem_domain_of_kpair_mem h0q; rw [h, zero_def] at this; exact not_mem_empty this
    rw [hdm] at hq'
    obtain ⟨htq, hcq⟩ := tl_fs hm hq'
    rw [value_eq hq' h0q] at hcq
    obtain ⟨d, hdf, hqd, hdD⟩ := h₁ n hn (tl q) (mem_finSeq_iff.2 ⟨m, hm, htq⟩)
      (tl_cons (a := a) (fs_sub hp) ▸ tl_mono hpq)
    refine ⟨cons a d, cons_fs ha hdf, hcq ▸ cons_mono hqd, (hD' _).2 ⟨kpair_mem_iff.2
      ⟨hn, cons_fs ha hdf⟩, ?_⟩⟩
    simp only [kpair.π₁_kpair, kpair.π₂_kpair, tl_cons (fs_sub hdf)]
    exact ⟨hdD, hdf⟩
  · obtain ⟨htr, hcr⟩ := tl_real hr
    rw [value_eq hr (hpr _ h0a)] at hcr
    rw [← hcr]
    refine hB _ htr (h₂ _ htr (tl_cons (a := a) (fs_sub hp) ▸ tl_mono hpr) fun n hn => ?_)
    obtain ⟨d, -, hdr, hdD⟩ := hrD n hn
    have := ((hD' _).1 hdD).2
    simp only [kpair.π₁_kpair, kpair.π₂_kpair] at this
    exact ⟨tl d, this.2, tl_mono hdr, this.1⟩

/-! ### The coloring lemma -/

/-- The core of the coloring lemma. `W₀` and `W₁` are the sets of sequences with colors `0`, `1`. -/
theorem coloring_core (hDC : DCReal M) {W₀ W₁ : M}
    (hdis : ∀ r ∈ (ω : M) ^ (ω : M), r ∈ W₀ → r ∉ W₁)
    (hL : ∀ a ∈ (ω : M), (∀ r ∈ (ω : M) ^ (ω : M), (r ∈ W₀ → cons a r ∈ W₀) ∧
        (r ∈ W₁ → cons a r ∈ W₁)) ∨
      ∀ r ∈ (ω : M) ^ (ω : M), (r ∈ W₀ → cons a r ∈ W₁) ∧ (r ∈ W₁ → cons a r ∈ W₀))
    (hflip : ∃ a ∈ (ω : M), ∀ r ∈ (ω : M) ^ (ω : M),
      (r ∈ W₀ → cons a r ∈ W₁) ∧ (r ∈ W₁ → cons a r ∈ W₀))
    (hne : ∃ p ∈ finSeq (ω : M), Com p W₀ ∨ Com p W₁) : False := by
  classical
  obtain ⟨p₀, hp₀, h₀, p₁, hp₁, h₁⟩ : ∃ p₀ ∈ finSeq (ω : M), Com p₀ W₀ ∧
      ∃ p₁ ∈ finSeq (ω : M), Com p₁ W₁ := by
    obtain ⟨a, ha, h⟩ := hflip
    obtain ⟨p, hp, h' | h'⟩ := hne
    · exact ⟨p, hp, h', _, cons_fs ha hp, h'.shift ha hp fun r hr => (h r hr).1⟩
    · exact ⟨_, cons_fs ha hp, h'.shift ha hp fun r hr => (h r hr).2, p, hp, h'⟩
  have key : ∀ n ∈ (ω : M), ∀ p ∈ (ω : M) ^ n, (∃ q ∈ finSeq (ω : M), p ⊆ q ∧ Com q W₀) ∧
      ∃ q ∈ finSeq (ω : M), p ⊆ q ∧ Com q W₁ := by
    apply naturalNumber_induction
    · clear * -; definability
    · intro p hp
      have : p ⊆ ∅ := fun z hz => by
        have := subset_prod_of_mem_function hp z hz
        obtain ⟨x, hx, -⟩ := mem_prod_iff.1 this
        exact absurd (zero_def (V := M) ▸ hx) not_mem_empty
      exact ⟨⟨p₀, hp₀, subset_trans this (empty_subset _), h₀⟩,
        p₁, hp₁, subset_trans this (empty_subset _), h₁⟩
    · intro n hn ih p hp
      obtain ⟨htp, hcp⟩ := tl_fs hn hp
      have ha : p ‘ 0 ∈ (ω : M) := value_fs_mem (mem_finSeq_iff.2 ⟨_, ω_succ_closed hn, hp⟩)
      obtain ⟨⟨q, hq, hpq, hq'⟩, s, hs, hps, hs'⟩ := ih _ htp
      have e₁ := cons_mono (a := p ‘ 0) hpq
      have e₂ := cons_mono (a := p ‘ 0) hps
      rw [hcp] at e₁ e₂
      rcases hL _ ha with h | h
      · exact ⟨⟨_, cons_fs ha hq, e₁, hq'.shift ha hq fun r hr => (h r hr).1⟩,
          _, cons_fs ha hs, e₂, hs'.shift ha hs fun r hr => (h r hr).2⟩
      · exact ⟨⟨_, cons_fs ha hs, e₂, hs'.shift ha hs fun r hr => (h r hr).2⟩,
          _, cons_fs ha hq, e₁, hq'.shift ha hq fun r hr => (h r hr).1⟩
  obtain ⟨hd, hp₁'⟩ := fs_dom hp₁
  obtain ⟨⟨q, hq, hpq, hq'⟩, -⟩ := key _ hd _ hp₁'
  obtain ⟨r, hr, -⟩ := (Com.inter hDC (C := (∅ : M)) (fun n => if n = 0 then W₀ else W₁)
    (by
      change ℒₛₑₜ-relation (fun y n : M => y = if n = 0 then W₀ else W₁)
      simp only [eq_ite_iff]; clear * -; definability)
    (fun n _ => by split_ifs; exacts [hq', h₁.mono_left hpq])
    fun r hr h => by
      have h₂ := h 0 zero_mem_ω
      have h₃ := h 1 one_mem_ω
      simp [FFL.FirstOrder.SetTheory.one_ne_zero] at h₂ h₃
      exact absurd h₃ (hdis r hr h₂)).nonempty hq
  exact not_mem_empty hr

/-- **The coloring lemma**, for a coloring given by a definable relation `W m r`: "`r` has the
color `m`". Only the colors `0` and `1` need to be exclusive. -/
theorem AD.coloring (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) (W : M → M → Prop)
    (hW : ℒₛₑₜ-relation W) (hcov : ∀ r ∈ (ω : M) ^ (ω : M), ∃ m ∈ (ω : M), W m r)
    (hdis : ∀ r ∈ (ω : M) ^ (ω : M), W 0 r → ¬ W 1 r)
    (hL : ∀ a ∈ (ω : M), (∀ r ∈ (ω : M) ^ (ω : M), (W 0 r → W 0 (cons a r)) ∧
        (W 1 r → W 1 (cons a r))) ∨
      ∀ r ∈ (ω : M) ^ (ω : M), (W 0 r → W 1 (cons a r)) ∧ (W 1 r → W 0 (cons a r)))
    (hflip : ∃ a ∈ (ω : M), ∀ r ∈ (ω : M) ^ (ω : M),
      (W 0 r → W 1 (cons a r)) ∧ (W 1 r → W 0 (cons a r)))
    (hin : ∀ m ∈ (ω : M), ∃ a ∈ (ω : M), (∀ r ∈ (ω : M) ^ (ω : M), W m r → W 0 (cons a r)) ∨
      ∀ r ∈ (ω : M) ^ (ω : M), W m r → W 1 (cons a r)) : False := by
  obtain ⟨V, hV⟩ := separation_exists ((ω : M) ×ˢ ((ω : M) ^ (ω : M)))
    (fun x => W (kpair.π₁ x) (kpair.π₂ x)) (by clear * - hW; definability)
  -- `B m` is the set of sequences with color `m`
  let B : M → M := fun m => {r ∈ (ω : M) ^ (ω : M) ; ⟨m, r⟩ₖ ∈ V}
  have hB : ∀ m ∈ (ω : M), ∀ r, r ∈ B m ↔ r ∈ (ω : M) ^ (ω : M) ∧ W m r := fun m hm r => by
    simp only [B, mem_sep_iff, hV, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair, hm, true_and]
    tauto
  have hBd : ℒₛₑₜ-function₁ B := by
    have : ℒₛₑₜ-relation (fun b m : M => ∀ r, r ∈ b ↔ r ∈ (ω : M) ^ (ω : M) ∧ ⟨m, r⟩ₖ ∈ V) := by
      clear * -; definability
    refine this.of_iff fun v => ?_
    simp only [mem_ext_iff (x := v 0), B, mem_sep_iff]
    exact Iff.rfl
  have h0 := hB 0 zero_mem_ω
  have h1 := hB 1 one_mem_ω
  have hc : ∀ a ∈ (ω : M), ∀ r ∈ (ω : M) ^ (ω : M), cons a r ∈ (ω : M) ^ (ω : M) := fun a ha r hr =>
    (cons_real ha hr).1
  refine coloring_core hDC (W₀ := B 0) (W₁ := B 1) (fun r hr h h' => hdis r hr ((h0 r).1 h).2
    ((h1 r).1 h').2) (fun a ha => ?_) ?_ ?_
  · refine (hL a ha).imp (fun h r hr => ?_) fun h r hr => ?_
    all_goals simp only [h0, h1, hr, hc a ha r hr, true_and]; exact h r hr
  · obtain ⟨a, ha, h⟩ := hflip
    exact ⟨a, ha, fun r hr => by simp only [h0, h1, hr, hc a ha r hr, true_and]; exact h r hr⟩
  · obtain ⟨m, hm, p, hp, hcom⟩ := hAD.exists_com hM hDC B hBd fun r hr => by
      obtain ⟨m, hm, h⟩ := hcov r hr; exact ⟨m, hm, (hB m hm r).2 ⟨hr, h⟩⟩
    obtain ⟨a, ha, h | h⟩ := hin m hm
    · exact ⟨_, cons_fs ha hp, .inl (hcom.shift ha hp fun r hr h' => (h0 _).2
        ⟨hc a ha r hr, h r hr ((hB m hm r).1 h').2⟩)⟩
    · exact ⟨_, cons_fs ha hp, .inr (hcom.shift ha hp fun r hr h' => (h1 _).2
        ⟨hc a ha r hr, h r hr ((hB m hm r).1 h').2⟩)⟩

/-- The form for a color function. -/
theorem AD.coloring_fun (hM : M ⊨ ZF) (hAD : AD M) (hDC : DCReal M) (v : M → M)
    (hv : ℒₛₑₜ-function₁ v) (hvω : ∀ r ∈ (ω : M) ^ (ω : M), v r ∈ (ω : M))
    (hL : ∀ a ∈ (ω : M),
      (∀ r ∈ (ω : M) ^ (ω : M), (v r = 0 → v (cons a r) = 0) ∧ (v r = 1 → v (cons a r) = 1)) ∨
      ∀ r ∈ (ω : M) ^ (ω : M), (v r = 0 → v (cons a r) = 1) ∧ (v r = 1 → v (cons a r) = 0))
    (hflip : ∃ a ∈ (ω : M), ∀ r ∈ (ω : M) ^ (ω : M),
      (v r = 0 → v (cons a r) = 1) ∧ (v r = 1 → v (cons a r) = 0))
    (hin : ∀ m ∈ (ω : M), ∃ a ∈ (ω : M), (∀ r ∈ (ω : M) ^ (ω : M), v r = m → v (cons a r) = 0) ∨
      ∀ r ∈ (ω : M) ^ (ω : M), v r = m → v (cons a r) = 1) : False :=
  hAD.coloring hM hDC (fun m r => v r = m) (by clear * - hv; definability)
    (fun r hr => ⟨_, hvω r hr, rfl⟩)
    (fun _ _ h h' => FFL.FirstOrder.SetTheory.one_ne_zero (h'.symm.trans h)) hL hflip hin

end ADPlus
