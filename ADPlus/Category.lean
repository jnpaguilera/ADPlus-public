import ADPlus.Trace

/-!
# Category for sequences over a countable alphabet

`ComOn Y p B` says that `B` contains all sequences `r ∈ Y ^ ω` above the finite sequence `p` that
meet countably many dense sets of finite sequences. `Com p B` is the case `Y = ω`.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Recursion and selection -/

/-- Recursion on `ω` with a step that depends on the stage. -/
theorem exists_natRec {X a : M} (S : M → M → M) (hS : ℒₛₑₜ-function₂ S) (ha : a ∈ X)
    (hX : ∀ n ∈ (ω : M), ∀ z ∈ X, S n z ∈ X) :
    ∃ f ∈ X ^ (ω : M), f ‘ 0 = a ∧ ∀ n ∈ (ω : M), f ‘ (succ n) = S n (f ‘ n) := by
  obtain ⟨G, hG, hGr⟩ := exists_graph (X := (ω : M) ×ˢ X) (Y := (ω : M) ×ˢ X)
    (fun p => ⟨succ (kpair.π₁ p), S (kpair.π₁ p) (kpair.π₂ p)⟩ₖ) (by clear * - hS; definability)
    fun p hp => by
      obtain ⟨n, hn, z, hz, rfl⟩ := mem_prod_iff.1 hp
      simpa using ⟨ω_succ_closed hn, hX n hn z hz⟩
  obtain ⟨g, hg, hg0, hgs⟩ := exists_iterate hG (kpair_mem_iff.2 ⟨zero_mem_ω, ha⟩)
  have hGv : ∀ p ∈ (ω : M) ×ˢ X, G ‘ p = ⟨succ (kpair.π₁ p), S (kpair.π₁ p) (kpair.π₂ p)⟩ₖ :=
    fun p hp => value_eq hG ((hGr _ _).2 ⟨hp, rfl⟩)
  have h₁ : ∀ n ∈ (ω : M), kpair.π₁ (g ‘ n) = n := by
    apply naturalNumber_induction
    · clear * -; definability
    · rw [hg0]; simp
    · intro n hn ih; rw [hgs n hn, hGv _ (value_mem hg hn)]; simp [ih]
  have h₂ : ∀ n ∈ (ω : M), kpair.π₂ (g ‘ n) ∈ X := fun n hn => by
    obtain ⟨m, -, z, hz, h⟩ := mem_prod_iff.1 (value_mem hg hn); rw [h]; simpa using hz
  obtain ⟨f, hf, hfr⟩ := exists_graph (X := (ω : M)) (Y := X) (fun n => kpair.π₂ (g ‘ n))
    (by clear * -; definability) h₂
  have hv : ∀ n ∈ (ω : M), f ‘ n = kpair.π₂ (g ‘ n) := fun n hn =>
      value_eq hf ((hfr _ _).2 ⟨hn, rfl⟩)
  refine ⟨f, hf, by rw [hv 0 zero_mem_ω, hg0]; simp, fun n hn => ?_⟩
  rw [hv _ (ω_succ_closed hn), hgs n hn, hGv _ (value_mem hg hn), kpair.π₂_kpair, h₁ n hn, hv n hn]

/-- Choice of finite sequences needs no choice principle. -/
theorem exists_select {X A c : M} (hc : c ∈ (ω : M) ^ A)
    (hci : ∀ s ∈ A, ∀ t ∈ A, c ‘ s = c ‘ t → s = t) (Q : M → M → Prop) (hQ : ℒₛₑₜ-relation Q)
    (h : ∀ x ∈ X, ∃ d ∈ A, Q x d) : ∃ G ∈ A ^ X, ∀ x ∈ X, Q x (G ‘ x) := by
  let Q' : M → M → Prop := fun x d => d ∈ A ∧ Q x d ∧ ∀ d' ∈ A, Q x d' → c ‘ d' ∉ c ‘ d
  have hQ' : ℒₛₑₜ-relation Q' := by unfold Q'; clear * - hQ; definability
  obtain ⟨G, hG⟩ := separation_exists (X ×ˢ A) (fun p => Q' (kpair.π₁ p) (kpair.π₂ p))
    (by clear * - hQ'; definability)
  have hG' : ∀ x d, ⟨x, d⟩ₖ ∈ G ↔ (x ∈ X ∧ d ∈ A) ∧ Q' x d := fun x d => by
    rw [hG, kpair_mem_iff]; simp
  have hGf : G ∈ A ^ X := mem_function.intro (fun p hp => ((hG p).1 hp).1) fun x hx => by
    obtain ⟨S, hS⟩ := separation_exists A (fun d => Q x d) (by clear * - hQ; definability)
    obtain ⟨d₀, hd₀, hQd⟩ := h x hx
    obtain ⟨d, hd, hmin⟩ := exists_least_value (S := S) (fun d => c ‘ d)
        (by clear * -; definability)
      (fun d hd => IsOrdinal.nat (value_mem hc ((hS d).1 hd).1)) ⟨d₀, (hS _).2 ⟨hd₀, hQd⟩⟩
    obtain ⟨hdA, hd⟩ := (hS d).1 hd
    refine ⟨d, (hG' _ _).2 ⟨⟨hx, hdA⟩, hdA, hd, fun d' hd' h' => hmin d' ((hS _).2 ⟨hd', h'⟩)⟩,
      fun d' hd' => ?_⟩
    obtain ⟨-, hd'A, hQd', hmin'⟩ := (hG' _ _).1 hd'
    have := IsOrdinal.nat (value_mem hc hdA)
    have := IsOrdinal.nat (value_mem hc hd'A)
    refine hci _ hd'A _ hdA ?_
    rcases IsOrdinal.mem_trichotomy (α := c ‘ d') (β := c ‘ d) with h₁ | h₁ | h₁
    exacts [absurd h₁ (hmin d' ((hS _).2 ⟨hd'A, hQd'⟩)), h₁, absurd h₁ (hmin' d hdA hd)]
  exact ⟨G, hGf, fun x hx => ((hG' _ _).1 (kpair_value_mem hGf hx)).2.2.1⟩

/-! ### Countable alphabets -/

/-- `Y` is nonempty, and the set of finite sequences of elements of `Y` is countable. -/
structure IsAlphabet (Y : M) : Prop where
  nonempty : ∃ y, y ∈ Y
  enum : ∃ e : M, IsEnum e (finSeq Y)

lemma isAlphabet_omega : IsAlphabet (ω : M) := ⟨⟨0, zero_mem_ω⟩, exists_enumeration⟩

lemma IsAlphabet.exists_code {Y : M} (hY : IsAlphabet Y) : ∃ c ∈ (ω : M) ^ finSeq Y,
    ∀ s ∈ finSeq Y, ∀ t ∈ finSeq Y, c ‘ s = c ‘ t → s = t := by
  obtain ⟨e, he⟩ := hY.enum
  obtain ⟨c, hc, h⟩ := exists_code_of_enum he
  exact ⟨c, hc, fun s hs t ht hst => by rw [← h s hs, ← h t ht, hst]⟩

/-! ### Finite sequences as initial segments -/

lemma subset_iff_restrict {p r X k : M} (hp : p ∈ X ^ k) (hr : r ∈ X ^ (ω : M)) (hk : k ∈ (ω : M)) :
    p ⊆ r ↔ r ↾ k = p := by
  constructor
  · intro h
    refine function_ext (restrict_mem_function hr hk) hp fun i hi y _ hy => ?_
    obtain ⟨hy, -⟩ := kpair_mem_restrict_iff.1 hy
    have h₁ := kpair_value_mem hp hi
    rwa [← value_eq hr hy, value_eq hr (h _ h₁)]
  · rintro rfl; exact restrict_subset _ _

lemma fs_dom {p X : M} (hp : p ∈ finSeq X) : domain p ∈ (ω : M) ∧ p ∈ X ^ domain p :=
  mem_finSeq_iff'.1 hp

lemma exists_above {Y p : M} (hY : ∃ y, y ∈ Y) (hp : p ∈ finSeq Y) : ∃ r ∈ Y ^ (ω : M), p ⊆ r := by
  obtain ⟨y₀, hy₀⟩ := hY
  obtain ⟨hd, h⟩ := fs_dom hp
  obtain ⟨r, hr, h'⟩ := exists_extension hd h hy₀
  exact ⟨r, hr, (subset_iff_restrict h hr hd).2 h'⟩

/-- Of two finite initial segments of a real the shorter one is contained in the longer one. -/
lemma sub_of_dom {p q r : M} (hr : IsFunction r) (hp : p ⊆ r) (hq : q ⊆ r)
    (hp' : IsFunction p) (h : domain p ⊆ domain q) : p ⊆ q := fun z hz => by
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.1 (subset_prod_of_mem_function hp'.mem_function z hz)
  obtain ⟨y', hy'⟩ := mem_domain_iff.1 (h x hx)
  rwa [IsFunction.unique (hp _ hz) (hq _ hy')]

lemma append_sub (p a : M) : p ⊆ append p a := fun z hz => by
  rw [append]; exact mem_insert.2 (.inr hz)

lemma append_fs {Y p a : M} (hp : p ∈ finSeq Y) (ha : a ∈ Y) :
    append p a ∈ finSeq Y ∧ domain (append p a) = succ (domain p) := by
  obtain ⟨hd, h⟩ := fs_dom hp
  have h' := append_mem_function h ha
  exact ⟨mem_finSeq_iff.2 ⟨_, ω_succ_closed hd, h'⟩, domain_eq_of_mem_function h'⟩

/-- The union of an increasing sequence of finite sequences extends to an infinite sequence. -/
lemma exists_limit {Y q : M} (hY : ∃ y, y ∈ Y) (hq : q ∈ finSeq Y ^ (ω : M))
    (h : ∀ n ∈ (ω : M), q ‘ n ⊆ q ‘ (succ n)) :
    ∃ r ∈ Y ^ (ω : M), ∀ n ∈ (ω : M), q ‘ n ⊆ r := by
  obtain ⟨y₀, hy₀⟩ := hY
  have hmono : ∀ n ∈ (ω : M), ∀ m ∈ n, q ‘ m ⊆ q ‘ n := by
    apply naturalNumber_induction
    · clear * -; definability
    · intro m hm; simp [zero_def] at hm
    · intro n hn ih m hm
      rcases mem_succ_iff.1 hm with rfl | hm
      exacts [h m hn, subset_trans (ih m hm) (h n hn)]
  have hf : ∀ n ∈ (ω : M), IsFunction (q ‘ n) := fun n hn =>
    IsFunction.of_mem (fs_dom (value_mem hq hn)).2
  have huniq : ∀ n ∈ (ω : M), ∀ m ∈ (ω : M), ∀ k y y', ⟨k, y⟩ₖ ∈ q ‘ n → ⟨k, y'⟩ₖ ∈ q ‘ m →
      y = y' := by
    intro n hn m hm k y y' h₁ h₂
    have := IsOrdinal.nat hn; have := IsOrdinal.nat hm
    have := hf n hn; have := hf m hm
    rcases IsOrdinal.mem_trichotomy (α := n) (β := m) with h' | rfl | h'
    · exact IsFunction.unique (hmono m hm n h' _ h₁) h₂
    · exact IsFunction.unique h₁ h₂
    · exact IsFunction.unique h₁ (hmono n hn m h' _ h₂)
  obtain ⟨r, hr⟩ := separation_exists ((ω : M) ×ˢ Y) (fun p => (∃ n ∈ (ω : M), p ∈ q ‘ n) ∨
    (kpair.π₂ p = y₀ ∧ ∀ n ∈ (ω : M), kpair.π₁ p ∉ domain (q ‘ n))) (by clear * -; definability)
  refine ⟨r, mem_function.intro (fun p hp => ((hr p).1 hp).1) fun k hk => ?_, fun n hn p hp =>
    (hr p).2 ⟨?_, .inl ⟨n, hn, hp⟩⟩⟩
  · by_cases hex : ∃ n ∈ (ω : M), k ∈ domain (q ‘ n)
    · obtain ⟨n, hn, hkn⟩ := hex
      obtain ⟨y, hy⟩ := mem_domain_iff.1 hkn
      have hyY := (mem_of_mem_functions (fs_dom (value_mem hq hn)).2 hy).2
      refine ⟨y, (hr _).2 ⟨kpair_mem_iff.2 ⟨hk, hyY⟩, .inl ⟨n, hn, hy⟩⟩, fun y' hy' => ?_⟩
      rcases ((hr _).1 hy').2 with ⟨m, hm, h₁⟩ | ⟨-, h₁⟩
      · exact huniq m hm n hn _ _ _ h₁ hy
      · exact absurd hkn (by simpa using h₁ n hn)
    · refine ⟨y₀, (hr _).2 ⟨by simp [hk, hy₀],
        .inr ⟨by simp, fun n hn h' => hex ⟨n, hn, by simpa using h'⟩⟩⟩,
        fun y' hy' => ?_⟩
      rcases ((hr _).1 hy').2 with ⟨m, hm, h₁⟩ | ⟨h₁, -⟩
      · exact absurd ⟨m, hm, mem_domain_of_kpair_mem h₁⟩ hex
      · simpa using h₁
  · obtain ⟨hd, h'⟩ := fs_dom (value_mem hq hn)
    exact prod_subset_prod_of_subset (subset_omega_of_mem _ hd) (subset_refl _) p
      (subset_prod_of_mem_function h' p hp)

/-! ### Comeager above a finite sequence -/

/-- `B` is comeager in the set of sequences `r ∈ Y ^ ω` extending the finite sequence `p`: there are
sets `D_n` of finite sequences, dense above `p`, such that every `r` above `p` that meets all of
them is in `B`. -/
def ComOn (Y p B : M) : Prop := ∃ D : M,
  (∀ n ∈ (ω : M), ∀ q ∈ finSeq Y, p ⊆ q → ∃ d ∈ finSeq Y, q ⊆ d ∧ ⟨n, d⟩ₖ ∈ D) ∧
  ∀ r ∈ Y ^ (ω : M), p ⊆ r →
    (∀ n ∈ (ω : M), ∃ d ∈ finSeq Y, d ⊆ r ∧ ⟨n, d⟩ₖ ∈ D) → r ∈ B

instance ComOn.kdefinable {K : Set M} : KDef₃ K (ComOn : M → M → M → Prop) :=
    by unfold ComOn; kdefinability

instance ComOn.definable : ℒₛₑₜ-relation₃[M] ComOn := KDef.definable (K := (∅ : Set M))
    inferInstance

lemma ComOn.mono_right {Y p B B' : M} (h : ComOn Y p B) (hB : ∀ r ∈ B, r ∈ Y ^ (ω : M) → r ∈ B') :
    ComOn Y p B' := by
  obtain ⟨D, h₁, h₂⟩ := h
  exact ⟨D, h₁, fun r hr hp hD => hB r (h₂ r hr hp hD) hr⟩

lemma ComOn.mono_left {Y p p' B : M} (h : ComOn Y p B) (hp : p ⊆ p') : ComOn Y p' B := by
  obtain ⟨D, h₁, h₂⟩ := h
  exact ⟨D, fun n hn q hq hpq => h₁ n hn q hq (subset_trans hp hpq), fun r hr hpr hD =>
    h₂ r hr (subset_trans hp hpr) hD⟩

/-- **Baire category theorem.** -/
theorem ComOn.nonempty {Y p B : M} (hY : IsAlphabet Y) (h : ComOn Y p B) (hp : p ∈ finSeq Y) :
    ∃ r ∈ B, r ∈ Y ^ (ω : M) ∧ p ⊆ r := by
  obtain ⟨D, h₁, h₂⟩ := h
  obtain ⟨c, hc, hci⟩ := hY.exists_code
  have hY := hY.nonempty
  obtain ⟨X, hX⟩ := separation_exists (finSeq Y) (fun q => p ⊆ q) (by clear * -; definability)
  obtain ⟨G, hG, hGs⟩ := exists_select (X := (ω : M) ×ˢ X) hc hci
    (fun x d => kpair.π₂ x ⊆ d ∧ ⟨kpair.π₁ x, d⟩ₖ ∈ D) (by clear * -; definability) fun x hx => by
      obtain ⟨n, hn, q, hq, rfl⟩ := mem_prod_iff.1 hx
      obtain ⟨hq, hpq⟩ := (hX q).1 hq
      simpa using h₁ n hn q hq hpq
  obtain ⟨f, hf, hf0, hfs⟩ := exists_natRec (X := X) (a := p) (fun n z => G ‘ ⟨n, z⟩ₖ)
    (by clear * -; definability) ((hX p).2 ⟨hp, subset_refl _⟩) fun n hn z hz => by
      have hnz := kpair_mem_iff.2 ⟨hn, hz⟩
      have := hGs _ hnz
      simp only [kpair.π₁_kpair, kpair.π₂_kpair] at this
      exact (hX _).2 ⟨value_mem hG hnz, subset_trans ((hX z).1 hz).2 this.1⟩
  have hs : ∀ n ∈ (ω : M), f ‘ n ⊆ f ‘ (succ n) ∧ ⟨n, f ‘ (succ n)⟩ₖ ∈ D := fun n hn => by
    have := hGs _ (kpair_mem_iff.2 ⟨hn, value_mem hf hn⟩)
    simpa [hfs n hn] using this
  have hf' : f ∈ finSeq Y ^ (ω : M) := mem_function_of_values (IsFunction.of_mem hf)
    (domain_eq_of_mem_function hf) fun n hn => ((hX _).1 (value_mem hf hn)).1
  obtain ⟨r, hr, hfr⟩ := exists_limit hY hf' fun n hn => (hs n hn).1
  have hpr : p ⊆ r := hf0 ▸ hfr 0 zero_mem_ω
  exact ⟨r, h₂ r hr hpr fun n hn => ⟨_, value_mem hf' (ω_succ_closed hn),
    hfr _ (ω_succ_closed hn), (hs n hn).2⟩, hr, hpr⟩

/-- `B` is comeager in the set of reals extending `p`. -/
abbrev Com (p B : M) : Prop := ComOn ω p B

instance Com.definable : ℒₛₑₜ-relation[M] Com := by unfold Com; definability

instance Com.kdefinable {K : Set M} : KDef₂ K (Com : M → M → Prop) := by unfold Com; kdefinability

lemma exists_real_above {p : M} (hp : p ∈ finSeq (ω : M)) : ∃ r ∈ (ω : M) ^ (ω : M), p ⊆ r :=
  exists_above ⟨0, zero_mem_ω⟩ hp

lemma exists_real_of_seq {q : M} (hq : q ∈ finSeq (ω : M) ^ (ω : M))
    (h : ∀ n ∈ (ω : M), q ‘ n ⊆ q ‘ (succ n)) :
    ∃ r ∈ (ω : M) ^ (ω : M), ∀ n ∈ (ω : M), q ‘ n ⊆ r := exists_limit ⟨0, zero_mem_ω⟩ hq h

lemma Com.mono_right {p B B' : M} (h : Com p B) (hB : ∀ r ∈ B, r ∈ (ω : M) ^ (ω : M) → r ∈ B') :
    Com p B' := ComOn.mono_right h hB

lemma Com.mono_left {p p' B : M} (h : Com p B) (hp : p ⊆ p') : Com p' B := ComOn.mono_left h hp

theorem Com.nonempty {p B : M} (h : Com p B) (hp : p ∈ finSeq (ω : M)) :
    ∃ r ∈ B, r ∈ (ω : M) ^ (ω : M) ∧ p ⊆ r := ComOn.nonempty isAlphabet_omega h hp

end ADPlus
