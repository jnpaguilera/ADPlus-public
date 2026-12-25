import ADPlus.DegreeSystem

/-!
# Degree systems exist

The functions are generated from the identity in `ω` many steps. At each step a sequence `E` of
functions is replaced by a sequence `E'` that lists the functions of `E` and all results of one
operation applied to them; the operation and its arguments are decoded from the index. The sequences
of all steps are then combined into one.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The value at `x` of the operation with number `i`, applied to the functions `f` and `g` and the
number `b`: `f`, pairing, the two evaluations of strategies, composition, and the `b`th projection.
-/
def OpVal (j c i f g b x y : M) : Prop :=
  (i = num 0 ∧ y = f ‘ x) ∨ (i = num 1 ∧ y = rpair j (f ‘ x) (g ‘ x)) ∨
  (i = num 2 ∧ y = LI c (f ‘ x) (g ‘ x)) ∨ (i = num 3 ∧ y = LII c (f ‘ x) (g ‘ x)) ∨
  (i = num 4 ∧ y = f ‘ (g ‘ x)) ∨
  ((i ≠ num 0 ∧ i ≠ num 1 ∧ i ≠ num 2 ∧ i ≠ num 3 ∧ i ≠ num 4) ∧ y = nth j (f ‘ x) b)

/-- `f` is a continuous function on the reals. -/
def IsCts (f : M) : Prop :=
  f ∈ ((ω : M) ^ (ω : M)) ^ ((ω : M) ^ (ω : M)) ∧ ContFn (fun x => f ‘ x)

lemma isCts_definable : ℒₛₑₜ-predicate[M] IsCts := by
  have : ℒₛₑₜ-predicate[M] (fun f => f ∈ ((ω : M) ^ (ω : M)) ^ ((ω : M) ^ (ω : M)) ∧ Cont f) := by
    definability
  refine this.of_iff fun v => and_congr_right fun h => ⟨fun h' => h'.cont, fun h' => ⟨fun x hx =>
    value_mem h hx, h'⟩⟩

/-- The operations have continuous values. -/
lemma exists_opVal {j c : M} (hj : IsCoding j) (hc : c ∈ (ω : M) ^ finSeq (ω : M)) {f g b : M}
    (hf : IsCts f) (hg : IsCts g) (hb : b ∈ (ω : M)) (i : M) :
    ∃ h : M, IsCts h ∧ ∀ x ∈ (ω : M) ^ (ω : M), OpVal j c i f g b x (h ‘ x) := by
  have mk : ∀ L : M → M, ContFn L → (ℒₛₑₜ-function₁ L) → ∃ h : M, IsCts h ∧
      ∀ x ∈ (ω : M) ^ (ω : M), h ‘ x = L x := fun L hL hd => by
    obtain ⟨h, hh, hhr⟩ := exists_graph (X := (ω : M) ^ (ω : M)) (Y := (ω : M) ^ (ω : M))
        L hd hL.mem
    have hv : ∀ x ∈ (ω : M) ^ (ω : M), h ‘ x = L x := fun x hx =>
        value_eq hh ((hhr _ _).2 ⟨hx, rfl⟩)
    refine ⟨h, ⟨hh, fun x hx => value_mem hh hx, fun p hp n hn => ?_⟩, hv⟩
    obtain ⟨k, hk, hk'⟩ := hL.cont p hp n hn
    exact ⟨k, hk, fun q hq hqp => by rw [hv q hq, hv p hp]; exact hk' q hq hqp⟩
  have df : ℒₛₑₜ-function₁ (fun x : M => f ‘ x) := by clear * -; definability
  have dg : ℒₛₑₜ-function₁ (fun x : M => g ‘ x) := by clear * -; definability
  by_cases h0 : i = num 0
  · exact ⟨f, hf, fun x _ => .inl ⟨h0, rfl⟩⟩
  by_cases h1 : i = num 1
  · obtain ⟨h, hh, hv⟩ := mk _ (hf.2.rpair hj hg.2) (by clear * -; definability)
    exact ⟨h, hh, fun x hx => .inr (.inl ⟨h1, hv x hx⟩)⟩
  by_cases h2 : i = num 2
  · obtain ⟨h, hh, hv⟩ := mk _ (hf.2.LI hc hg.2 dg) (by clear * -; definability)
    exact ⟨h, hh, fun x hx => .inr (.inr (.inl ⟨h2, hv x hx⟩))⟩
  by_cases h3 : i = num 3
  · obtain ⟨h, hh, hv⟩ := mk _ (hf.2.LII hc hg.2 dg) (by clear * -; definability)
    exact ⟨h, hh, fun x hx => .inr (.inr (.inr (.inl ⟨h3, hv x hx⟩)))⟩
  by_cases h4 : i = num 4
  · obtain ⟨h, hh, hv⟩ := mk _ (hf.2.comp hg.2 dg) (by clear * -; definability)
    exact ⟨h, hh, fun x hx => .inr (.inr (.inr (.inr (.inl ⟨h4, hv x hx⟩))))⟩
  · obtain ⟨h, hh, hv⟩ := mk _ ((ContFn.nth hj hb).comp hf.2 df) (by clear * -; definability)
    exact ⟨h, hh, fun x hx => .inr (.inr (.inr (.inr (.inr ⟨⟨h0, h1, h2, h3, h4⟩, hv x hx⟩))))⟩

lemma OpVal.unique {j c i f g b x y y' : M} (h : OpVal j c i f g b x y)
    (h' : OpVal j c i f g b x y') :
    y = y' := by
  have hn : ∀ {m n : ℕ}, m ≠ n → (num m : M) ≠ num n := fun h h' => h (num_inj h')
  unfold OpVal at h h'
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h, rfl⟩ <;>
  rcases h' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
  first
  | exact h₂.symm
  | exact absurd h₁ (hn (by decide))
  | exact absurd rfl h₁.1
  | exact absurd rfl h₁.2.1
  | exact absurd rfl h₁.2.2.1
  | exact absurd rfl h₁.2.2.2.1
  | exact absurd rfl h₁.2.2.2.2
  | exact absurd h₁ h.1
  | exact absurd h₁ h.2.1
  | exact absurd h₁ h.2.2.1
  | exact absurd h₁ h.2.2.2.1
  | exact absurd h₁ h.2.2.2.2

/-- The set of continuous functions on the reals. -/
lemma exists_ctsSet : ∃ C : M, ∀ f, f ∈ C ↔ IsCts f := by
  have := isCts_definable (M := M)
  obtain ⟨C, hC⟩ := separation_exists (((ω : M) ^ (ω : M)) ^ ((ω : M) ^ (ω : M))) IsCts this
  exact ⟨C, fun f => by rw [hC]; exact and_iff_right_of_imp fun h => h.1⟩

/-- `g` is the function with index `e` obtained from the sequence `E` in one step. -/
def GenAt (j c d₀ d₁ d₂ E e g : M) : Prop :=
  IsCts g ∧ ∀ x ∈ (ω : M) ^ (ω : M),
    OpVal j c (d₀ ‘ e) (E ‘ (d₁ ‘ e)) (E ‘ (d₂ ‘ e)) (d₂ ‘ e) x (g ‘ x)

lemma genAt_definable (j c d₀ d₁ d₂ : M) : ℒₛₑₜ-relation₃ (GenAt j c d₀ d₁ d₂) := by
  have hc := isCts_definable (M := M)
  unfold GenAt OpVal
  refine .and ?_ (.all (.imp ?_ (.or ?_ (.or ?_ (.or ?_ (.or ?_ (.or ?_ ?_)))))))
  · clear * - hc; definability
  all_goals clear * -; definability

/-- Functions on the same set with the same values are equal. -/
lemma fun_ext_mem {X Y Z f g : M} (hf : f ∈ Y ^ X) (hg : g ∈ Z ^ X) (h : ∀ x ∈ X, f ‘ x = g ‘ x) :
    f = g :=
  fun_ext_value (IsFunction.of_mem hf) (IsFunction.of_mem hg)
    ((domain_eq_of_mem_function hf).trans (domain_eq_of_mem_function hg).symm) fun x hx =>
      h x (domain_eq_of_mem_function hf ▸ hx)

/-- A sequence of continuous functions obtained by choosing, for each index, the unique function
with a given property. -/
lemma exists_seq_of_unique {C : M} (Q : M → M → Prop) (hQ : ℒₛₑₜ-relation Q)
    (h : ∀ e ∈ (ω : M), ∃ g ∈ C, Q e g) (hu : ∀ e g g', Q e g → Q e g' → g ∈ C → g' ∈ C → g = g') :
    ∃ E ∈ C ^ (ω : M), ∀ e ∈ (ω : M), Q e (E ‘ e) := by
  obtain ⟨E, hE⟩ := separation_exists ((ω : M) ×ˢ C) (fun p => Q (kpair.π₁ p) (kpair.π₂ p))
    (by clear * - hQ; definability)
  have hE' : ∀ e g, ⟨e, g⟩ₖ ∈ E ↔ (e ∈ (ω : M) ∧ g ∈ C) ∧ Q e g := fun e g => by
    rw [hE]; simp only [kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  have hf : E ∈ C ^ (ω : M) := mem_function.intro (fun p hp => ((hE p).1 hp).1) fun e he => by
    obtain ⟨g, hg, hq⟩ := h e he
    exact ⟨g, (hE' _ _).2 ⟨⟨he, hg⟩, hq⟩, fun g' h' =>
      hu e _ _ ((hE' _ _).1 h').2 hq ((hE' _ _).1 h').1.2 hg⟩
  exact ⟨E, hf, fun e he => ((hE' _ _).1 (kpair_value_mem hf he)).2⟩

/-- The sequence `T` of the sequences of functions obtained in `n` steps. -/
lemma exists_generation {j c d₀ d₁ d₂ C : M} (hj : IsCoding j) (hc : c ∈ (ω : M) ^ finSeq (ω : M))
    (hd : ∀ e ∈ (ω : M), d₀ ‘ e ∈ (ω : M) ∧ d₁ ‘ e ∈ (ω : M) ∧ d₂ ‘ e ∈ (ω : M))
    (hC : ∀ f, f ∈ C ↔ IsCts f) : ∃ T : M, (∀ n ∈ (ω : M), T ‘ n ∈ C ^ (ω : M)) ∧
      (∀ e ∈ (ω : M), (T ‘ 0) ‘ e = identity ((ω : M) ^ (ω : M))) ∧
      ∀ n ∈ (ω : M), ∀ e ∈ (ω : M), GenAt j c d₀ d₁ d₂ (T ‘ n) e ((T ‘ (succ n)) ‘ e) := by
  have hGd := genAt_definable j c d₀ d₁ d₂
  have hGu : ∀ E e g g', GenAt j c d₀ d₁ d₂ E e g → GenAt j c d₀ d₁ d₂ E e g' → g = g' :=
    fun E e g g' h h' => fun_ext_mem h.1.1 h'.1.1 fun x hx => (h.2 x hx).unique (h'.2 x hx)
  -- one step, as a function on the sequences of continuous functions
  have hstep : ∀ E ∈ C ^ (ω : M), ∃ E' ∈ C ^ (ω : M), ∀ e ∈ (ω : M),
      GenAt j c d₀ d₁ d₂ E e (E' ‘ e) :=
    fun E hE => exists_seq_of_unique (GenAt j c d₀ d₁ d₂ E) (by clear * - hGd; definability)
      (fun e he => by
        obtain ⟨-, h₁, h₂⟩ := hd e he
        obtain ⟨h, hh, hv⟩ := exists_opVal hj hc ((hC _).1 (value_mem hE h₁))
            ((hC _).1 (value_mem hE h₂))
          h₂ (d₀ ‘ e)
        exact ⟨h, (hC h).2 hh, hh, hv⟩) fun e g g' h h' _ _ => hGu E e g g' h h'
  obtain ⟨Φ, hΦ⟩ := separation_exists ((C ^ (ω : M)) ×ˢ (C ^ (ω : M)))
    (fun p => ∀ e ∈ (ω : M), GenAt j c d₀ d₁ d₂ (kpair.π₁ p) e ((kpair.π₂ p) ‘ e))
    (by clear * - hGd; definability)
  have hΦ' : ∀ E E', ⟨E, E'⟩ₖ ∈ Φ ↔ (E ∈ C ^ (ω : M) ∧ E' ∈ C ^ (ω : M)) ∧
      ∀ e ∈ (ω : M), GenAt j c d₀ d₁ d₂ E e (E' ‘ e) := fun E E' => by
    rw [hΦ]; simp only [kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  have hΦf : Φ ∈ (C ^ (ω : M)) ^ (C ^ (ω : M)) := mem_function.intro (fun p hp => ((hΦ p).1 hp).1)
    fun E hE => by
      obtain ⟨E', hE', h⟩ := hstep E hE
      refine ⟨E', (hΦ' _ _).2 ⟨⟨hE, hE'⟩, h⟩, fun E'' h' => ?_⟩
      obtain ⟨⟨-, hE''⟩, h'⟩ := (hΦ' _ _).1 h'
      exact fun_ext_mem hE'' hE' fun e he => hGu E e _ _ (h' e he) (h e he)
  -- the constant sequence of the identity
  have hid : (identity ((ω : M) ^ (ω : M))) ∈ C := by
    have h := identity_mem_function ((ω : M) ^ (ω : M))
    have hv : ∀ x ∈ (ω : M) ^ (ω : M), (identity ((ω : M) ^ (ω : M))) ‘ x = x := fun x hx =>
      value_eq h (kpair_mem_identity_iff.2 ⟨hx, rfl⟩)
    refine (hC _).2 ⟨h, fun x hx => value_mem h hx, fun p hp n hn => ?_⟩
    obtain ⟨k, hk, hk'⟩ := ContFn.id.cont p hp n hn
    exact ⟨k, hk, fun q hq hqp => by rw [hv q hq, hv p hp]; exact hk' q hq hqp⟩
  obtain ⟨E₀, hE₀, hE₀r⟩ := exists_graph (X := (ω : M)) (Y := C)
    (fun _ => identity ((ω : M) ^ (ω : M))) (by definability) fun _ _ => hid
  obtain ⟨T, hT, hT0, hTs⟩ := exists_iterate hΦf hE₀
  have hTn : ∀ n ∈ (ω : M), T ‘ n ∈ C ^ (ω : M) := fun n hn => value_mem hT hn
  have hTg : ∀ n ∈ (ω : M), ∀ e ∈ (ω : M), GenAt j c d₀ d₁ d₂ (T ‘ n) e ((T ‘ (succ n)) ‘ e) := by
    intro n hn
    have := kpair_value_mem hΦf (hTn n hn)
    rw [← hTs n hn] at this
    exact ((hΦ' _ _).1 this).2
  exact ⟨T, hTn, fun e he => by rw [hT0]; exact value_eq hE₀ ((hE₀r _ _).2 ⟨he, rfl⟩), hTg⟩

/-- **A degree system exists.** -/
theorem exists_isDegSys : ∃ j c F : M, IsDegSys j c F := by
  obtain ⟨j, hj⟩ := exists_coding_seq (M := M)
  obtain ⟨c, hc, hci⟩ := exists_injection (M := M)
  obtain ⟨d₀, d₁, d₂, hd, hdec⟩ := exists_decode₃ (M := M)
  obtain ⟨C, hC⟩ := exists_ctsSet (M := M)
  obtain ⟨T, hTn, hT0, hTg⟩ := exists_generation hj hc hd hC
  have h0 : ∀ i : ℕ, (num i : M) ∈ (ω : M) := num_mem_ω
  -- the functions listed at one step are listed at all later steps
  have hmono : ∀ m ∈ (ω : M), ∀ n ∈ (ω : M), ∀ a ∈ (ω : M), n ⊆ m →
      ∃ a' ∈ (ω : M), (T ‘ m) ‘ a' = (T ‘ n) ‘ a := by
    apply naturalNumber_induction
    · clear * -; definability
    · intro n _ a ha hn
      obtain rfl : n = 0 := subset_antisymm hn (by simp [zero_def])
      exact ⟨a, ha, rfl⟩
    · intro m hm ih n hn a ha hnm
      rcases nat_subset_or hn hm with h | h
      · obtain ⟨a', ha', h'⟩ := ih n hn a ha h
        obtain ⟨e, he, e₀, e₁, -⟩ := hdec _ (h0 0) a' ha' 0 zero_mem_ω
        refine ⟨e, he, ?_⟩
        rw [← h']
        obtain ⟨hg, hv⟩ := hTg m hm e he
        refine fun_ext_mem hg.1 ((hC _).1 (value_mem (hTn m hm) ha')).1 fun x hx => ?_
        exact (hv x hx).unique (.inl ⟨e₀, by rw [e₁]⟩)
      · refine ⟨a, ha, ?_⟩
        rw [subset_antisymm hnm fun x hx => (mem_succ_iff.1 hx).elim (fun h' => h' ▸ h) fun hx =>
          (IsOrdinal.nat hn).transitive _ h _ hx]
  -- all functions in one sequence
  obtain ⟨F, hF, hFr⟩ := exists_graph (X := (ω : M)) (Y := C)
    (fun k => (T ‘ (d₁ ‘ k)) ‘ (d₂ ‘ k)) (by clear * -; definability) fun k hk =>
      value_mem (hTn _ (hd k hk).2.1) (hd k hk).2.2
  have hFv : ∀ k ∈ (ω : M), F ‘ k = (T ‘ (d₁ ‘ k)) ‘ (d₂ ‘ k) := fun k hk =>
    value_eq hF ((hFr _ _).2 ⟨hk, rfl⟩)
  have hFs : ∀ n ∈ (ω : M), ∀ a ∈ (ω : M), ∃ k ∈ (ω : M), F ‘ k = (T ‘ n) ‘ a := fun n hn a ha => by
    obtain ⟨k, hk, -, k₁, k₂⟩ := hdec 0 zero_mem_ω n hn a ha
    exact ⟨k, hk, by rw [hFv k hk, k₁, k₂]⟩
  have hFC : ∀ k ∈ (ω : M), IsCts (F ‘ k) := fun k hk => (hC _).1 (value_mem hF hk)
  -- closure under a binary operation
  have hop : ∀ i ∈ (ω : M), ∀ e ∈ (ω : M), ∀ d ∈ (ω : M), ∃ b, ∃ k ∈ (ω : M), ∀ x ∈ (ω : M)
      ^ (ω : M),
      OpVal j c i (F ‘ e) (F ‘ d) b x ((F ‘ k) ‘ x) := by
    intro i hi e he d hd'
    obtain ⟨m, hm, m₁, m₂⟩ := exists_nat_max (hd e he).2.1 (hd d hd').2.1
    obtain ⟨a, ha, ha'⟩ := hmono m hm _ (hd e he).2.1 _ (hd e he).2.2 m₁
    obtain ⟨b, hb, hb'⟩ := hmono m hm _ (hd d hd').2.1 _ (hd d hd').2.2 m₂
    obtain ⟨u, hu, u₀, u₁, u₂⟩ := hdec i hi a ha b hb
    obtain ⟨k, hk, hk'⟩ := hFs (succ m) (ω_succ_closed hm) u hu
    refine ⟨b, k, hk, fun x hx => ?_⟩
    have := (hTg m hm u hu).2 x hx
    rwa [u₀, u₁, u₂, ha', hb', ← hFv e he, ← hFv d hd', ← hk'] at this
  -- closure under projections
  have hpr : ∀ i ∈ (ω : M), ∀ e ∈ (ω : M), ∀ b ∈ (ω : M), ∃ g, ∃ k ∈ (ω : M), ∀ x ∈ (ω : M)
      ^ (ω : M),
      OpVal j c i (F ‘ e) g b x ((F ‘ k) ‘ x) := by
    intro i hi e he b hb
    obtain ⟨u, hu, u₀, u₁, u₂⟩ := hdec i hi _ (hd e he).2.2 b hb
    have hm := (hd e he).2.1
    obtain ⟨k, hk, hk'⟩ := hFs _ (ω_succ_closed hm) u hu
    refine ⟨(T ‘ (d₁ ‘ e)) ‘ b, k, hk, fun x hx => ?_⟩
    have := (hTg _ hm u hu).2 x hx
    rwa [u₀, u₁, u₂, ← hFv e he, ← hk'] at this
  have hn : ∀ {m n : ℕ}, m ≠ n → (num m : M) ≠ num n := fun h h' => h (num_inj h')
  refine ⟨j, c, F, hj, hc, hci, fun e he => (hFC e he).1, fun e he => (hFC e he).2, ?_, ?_, ?_, ?_,
      ?_, ?_⟩
  · obtain ⟨k, hk, hk'⟩ := hFs 0 zero_mem_ω 0 zero_mem_ω
    refine ⟨k, hk, fun x hx => ?_⟩
    rw [rev, hk', hT0 0 zero_mem_ω]
    exact value_eq (identity_mem_function _) (kpair_mem_identity_iff.2 ⟨hx, rfl⟩)
  · intro e he d hd'
    obtain ⟨b, k, hk, h⟩ := hop _ (h0 4) e he d hd'
    exact ⟨k, hk, fun x hx => (h x hx).unique (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))⟩
  · intro e he d hd'
    obtain ⟨b, k, hk, h⟩ := hop _ (h0 1) e he d hd'
    exact ⟨k, hk, fun x hx => (h x hx).unique (.inr (.inl ⟨rfl, rfl⟩))⟩
  · intro e he n hn'
    obtain ⟨g, k, hk, h⟩ := hpr _ (h0 5) e he n hn'
    exact ⟨k, hk, fun x hx => (h x hx).unique (.inr (.inr (.inr (.inr (.inr
      ⟨⟨hn (by decide), hn (by decide), hn (by decide), hn (by decide), hn (by decide)⟩, rfl⟩)))))⟩
  · intro e he d hd'
    obtain ⟨b, k, hk, h⟩ := hop _ (h0 2) e he d hd'
    exact ⟨k, hk, fun x hx => (h x hx).unique (.inr (.inr (.inl ⟨rfl, rfl⟩)))⟩
  · intro e he d hd'
    obtain ⟨b, k, hk, h⟩ := hop _ (h0 3) e he d hd'
    exact ⟨k, hk, fun x hx => (h x hx).unique (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))⟩

end ADPlus
