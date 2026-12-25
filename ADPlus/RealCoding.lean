import ADPlus.AD
import ADPlus.Constructible

/-!
# Coding sequences of reals by reals

Everything takes place in an arbitrary model `M` of ZF. We construct in `M` a sequence `j` of
functions `j(n) : ω → ω` that are injective and have pairwise disjoint ranges. A real `z` then codes
the sequence of reals `z ∘ j(0), z ∘ j(1), …`, and every sequence of reals in `M` is coded by some
real (`exists_code`).

A set is a *real image* (`IsRealImage`) if it is contained in the range of a function on a set of
reals. The bottom level of the hierarchy for `L(D, ℝ)` is one (`isRealImage_transClosure`).
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

instance compose_definable : ℒₛₑₜ-function₂[M] compose := by
  have : ℒₛₑₜ-relation₃[M] (fun z R S => ∀ p, p ∈ z ↔ ∃ x y w, ⟨x, y⟩ₖ ∈ R ∧
      ⟨y, w⟩ₖ ∈ S ∧ p = ⟨x, w⟩ₖ) := by definability
  refine this.of_iff fun v => ?_
  simp only [mem_ext_iff (x := v 0), mem_compose_iff]
  exact Iff.rfl

lemma value_compose {f g X Y Z x : M} (hf : f ∈ Y ^ X) (hg : g ∈ Z ^ Y) (hx : x ∈ X) :
    (compose f g) ‘ x = g ‘ (f ‘ x) :=
  value_eq (compose_function hf hg) (kpair_mem_compose_iff.2
    ⟨_, kpair_value_mem hf hx, kpair_value_mem hg (value_mem hf hx)⟩)

/-- Every natural number is `0` or a successor. -/
lemma zero_or_succ : ∀ n ∈ (ω : M), n = 0 ∨ ∃ m ∈ (ω : M), n = succ m := by
  apply naturalNumber_induction
  · definability
  · exact .inl rfl
  · exact fun m hm _ => .inr ⟨m, hm, rfl⟩

lemma succ_ne_zero (n : M) : succ n ≠ 0 := fun h => by
  have : n ∈ (0 : M) := h ▸ mem_succ_self n
  simp [zero_def] at this

/-- There are injective functions `ω → ω` with disjoint ranges. -/
lemma exists_even_odd : ∃ d₀ ∈ (ω : M) ^ (ω : M), ∃ d₁ ∈ (ω : M) ^ (ω : M),
    (∀ k ∈ (ω : M), ∀ l ∈ (ω : M), d₀ ‘ k = d₀ ‘ l → k = l) ∧
    (∀ k ∈ (ω : M), ∀ l ∈ (ω : M), d₁ ‘ k = d₁ ‘ l → k = l) ∧
    ∀ k ∈ (ω : M), ∀ l ∈ (ω : M), d₀ ‘ k ≠ d₁ ‘ l := by
  -- `d₀(k) = 2k` and `d₁(k) = 2k + 1`
  obtain ⟨F, hF, hFr⟩ := exists_graph (X := (ω : M)) (Y := (ω : M)) (fun x => succ (succ x))
    (by definability) fun x hx => ω_succ_closed (ω_succ_closed hx)
  obtain ⟨d, hd, hd0, hds⟩ := exists_iterate hF zero_mem_ω
  have hstep : ∀ n ∈ (ω : M), d ‘ (succ n) = succ (succ (d ‘ n)) := fun n hn => by
    rw [hds n hn, value_eq hF ((hFr _ _).2 ⟨value_mem hd hn, rfl⟩)]
  obtain ⟨e, he, her⟩ := exists_graph (X := (ω : M)) (Y := (ω : M)) (fun x => succ (d ‘ x))
    (by definability) fun x hx => ω_succ_closed (value_mem hd hx)
  have hev : ∀ n ∈ (ω : M), e ‘ n = succ (d ‘ n) := fun n hn =>
    value_eq he ((her _ _).2 ⟨hn, rfl⟩)
  have hinj : ∀ k ∈ (ω : M), ∀ l ∈ (ω : M), d ‘ k = d ‘ l → k = l := by
    apply naturalNumber_induction
    · clear * -; definability
    · intro l hl h
      rcases zero_or_succ l hl with rfl | ⟨m, hm, rfl⟩
      · rfl
      · rw [hd0, hstep m hm] at h; exact absurd h.symm (succ_ne_zero _)
    · intro k hk ih l hl h
      rcases zero_or_succ l hl with rfl | ⟨m, hm, rfl⟩
      · rw [hd0, hstep k hk] at h; exact absurd h (succ_ne_zero _)
      · rw [hstep k hk, hstep m hm, succ_inj, succ_inj] at h
        rw [ih m hm h]
  have hdisj : ∀ k ∈ (ω : M), ∀ l ∈ (ω : M), d ‘ k ≠ succ (d ‘ l) := by
    apply naturalNumber_induction
    · clear * -; definability
    · intro l hl h; rw [hd0] at h; exact succ_ne_zero _ h.symm
    · intro k hk ih l hl h
      rw [hstep k hk, succ_inj] at h
      rcases zero_or_succ l hl with rfl | ⟨m, hm, rfl⟩
      · rw [hd0] at h; exact succ_ne_zero _ h
      · rw [hstep m hm, succ_inj] at h; exact ih m hm h
  refine ⟨d, hd, e, he, hinj, fun k hk l hl h => ?_, fun k hk l hl => ?_⟩
  · rw [hev k hk, hev l hl, succ_inj] at h; exact hinj k hk l hl h
  · rw [hev l hl]; exact hdisj k hk l hl

/-- `j` is a sequence of injective functions `ω → ω` with pairwise disjoint ranges. -/
def IsCoding (j : M) : Prop :=
  j ∈ ((ω : M) ^ (ω : M)) ^ (ω : M) ∧
    ∀ n ∈ (ω : M), ∀ m ∈ (ω : M), ∀ k ∈ (ω : M), ∀ l ∈ (ω : M),
      (j ‘ n) ‘ k = (j ‘ m) ‘ l → n = m ∧ k = l

theorem exists_coding_seq : ∃ j : M, IsCoding j := by
  obtain ⟨d₀, hd₀, d₁, hd₁, h₀, h₁, h₀₁⟩ := exists_even_odd (M := M)
  -- `j(n) = d₁ⁿ ∘ d₀`
  obtain ⟨F, hF, hFr⟩ := exists_graph (X := (ω : M) ^ (ω : M)) (Y := (ω : M) ^ (ω : M))
    (fun x => compose x d₁) (by definability) fun x hx => compose_function hx hd₁
  obtain ⟨j, hj, hj0, hjs⟩ := exists_iterate hF hd₀
  have hstep : ∀ n ∈ (ω : M), ∀ k ∈ (ω : M), (j ‘ (succ n)) ‘ k = d₁ ‘ ((j ‘ n) ‘ k) :=
    fun n hn k hk => by
      rw [hjs n hn, value_eq hF ((hFr _ _).2 ⟨value_mem hj hn, rfl⟩),
        value_compose (value_mem hj hn) hd₁ hk]
  have hval : ∀ n ∈ (ω : M), ∀ k ∈ (ω : M), (j ‘ n) ‘ k ∈ (ω : M) := fun n hn k hk =>
    value_mem (value_mem hj hn) hk
  refine ⟨j, hj, ?_⟩
  apply naturalNumber_induction
  · clear * -; definability
  · intro m hm k hk l hl h
    rcases zero_or_succ m hm with rfl | ⟨i, hi, rfl⟩
    · rw [hj0] at h; exact ⟨rfl, h₀ k hk l hl h⟩
    · rw [hj0, hstep i hi l hl] at h; exact absurd h (h₀₁ k hk _ (hval i hi l hl))
  · intro n hn ih m hm k hk l hl h
    rcases zero_or_succ m hm with rfl | ⟨i, hi, rfl⟩
    · rw [hj0, hstep n hn k hk] at h; exact absurd h.symm (h₀₁ l hl _ (hval n hn k hk))
    · rw [hstep n hn k hk, hstep i hi l hl] at h
      obtain ⟨rfl, rfl⟩ := ih i hi k hk l hl (h₁ _ (hval n hn k hk) _ (hval i hi l hl) h)
      exact ⟨rfl, rfl⟩

/-- The `n`th real coded by the real `z`. -/
noncomputable def nth (j z n : M) : M := compose (j ‘ n) z

instance nth_definable : ℒₛₑₜ-function₃[M] nth := by unfold nth; definability

lemma nth_mem {j z n : M} (hj : IsCoding j) (hz : z ∈ (ω : M) ^ (ω : M)) (hn : n ∈ (ω : M)) :
    nth j z n ∈ (ω : M) ^ (ω : M) := compose_function (value_mem hj.1 hn) hz

/-- Every sequence of reals is coded by a real. -/
theorem exists_code {j h : M} (hj : IsCoding j) (hh : h ∈ ((ω : M) ^ (ω : M)) ^ (ω : M)) :
    ∃ z ∈ (ω : M) ^ (ω : M), ∀ n ∈ (ω : M), nth j z n = h ‘ n := by
  have hjv : ∀ n ∈ (ω : M), ∀ k ∈ (ω : M), (j ‘ n) ‘ k ∈ (ω : M) := fun n hn k hk =>
    value_mem (value_mem hj.1 hn) hk
  have hhv : ∀ n ∈ (ω : M), ∀ k ∈ (ω : M), (h ‘ n) ‘ k ∈ (ω : M) := fun n hn k hk =>
    value_mem (value_mem hh hn) hk
  -- `z` sends `j(n)(k)` to `h(n)(k)`, and all other numbers to `0`
  obtain ⟨z, hz⟩ := separation_exists ((ω : M) ×ˢ (ω : M)) (fun p =>
    (∃ n ∈ (ω : M), ∃ k ∈ (ω : M), p = ⟨(j ‘ n) ‘ k, (h ‘ n) ‘ k⟩ₖ) ∨
      ∃ m, p = ⟨m, 0⟩ₖ ∧ ∀ n ∈ (ω : M), ∀ k ∈ (ω : M), m ≠ (j ‘ n) ‘ k)
    (by clear * -; definability)
  have hzj : ∀ n ∈ (ω : M), ∀ k ∈ (ω : M), ∀ w, ⟨(j ‘ n) ‘ k, w⟩ₖ ∈ z ↔ w = (h ‘ n) ‘ k := by
    intro n hn k hk w
    rw [hz]
    constructor
    · rintro ⟨-, ⟨n', hn', k', hk', h'⟩ | ⟨m, h', hm⟩⟩
      · obtain ⟨h₁, rfl⟩ := kpair_iff.1 h'
        obtain ⟨rfl, rfl⟩ := hj.2 n hn n' hn' k hk k' hk' h₁
        rfl
      · exact absurd (kpair_iff.1 h').1.symm (hm n hn k hk)
    · rintro rfl
      exact ⟨kpair_mem_iff.2 ⟨hjv n hn k hk, hhv n hn k hk⟩, .inl ⟨n, hn, k, hk, rfl⟩⟩
  have hzf : z ∈ (ω : M) ^ (ω : M) := by
    refine mem_function.intro (fun p hp => ((hz p).1 hp).1) fun m hm => ?_
    by_cases hmj : ∃ n ∈ (ω : M), ∃ k ∈ (ω : M), m = (j ‘ n) ‘ k
    · obtain ⟨n, hn, k, hk, rfl⟩ := hmj
      exact ⟨(h ‘ n) ‘ k, (hzj n hn k hk _).2 rfl, fun w hw => (hzj n hn k hk w).1 hw⟩
    · have hmj' : ∀ n ∈ (ω : M), ∀ k ∈ (ω : M), m ≠ (j ‘ n) ‘ k := fun n hn k hk h =>
        hmj ⟨n, hn, k, hk, h⟩
      refine ⟨0, (hz _).2 ⟨by simp [hm], .inr ⟨m, rfl, hmj'⟩⟩, fun w hw => ?_⟩
      rcases ((hz _).1 hw).2 with ⟨n, hn, k, hk, h'⟩ | ⟨m', h', -⟩
      · exact absurd (kpair_iff.1 h').1 (hmj' n hn k hk)
      · exact (kpair_iff.1 h').2
  refine ⟨z, hzf, fun n hn => play_ext (nth_mem hj hzf hn) (value_mem hh hn) fun k hk => ?_⟩
  rw [nth, value_compose (value_mem hj.1 hn) hzf hk]
  exact value_eq hzf ((hzj n hn k hk _).2 rfl)

/-- Any three reals are coded by one. -/
theorem exists_code₃ {j a b c : M} (hj : IsCoding j) (ha : a ∈ (ω : M) ^ (ω : M))
    (hb : b ∈ (ω : M) ^ (ω : M)) (hc : c ∈ (ω : M) ^ (ω : M)) :
    ∃ z ∈ (ω : M) ^ (ω : M), nth j z 0 = a ∧ nth j z 1 = b ∧ nth j z 2 = c := by
  classical
  have h02 : (2 : M) ≠ 0 := fun h => by
    have : (0 : M) ∈ (2 : M) := (mem_two_iff 0).2 (.inl rfl)
    exact mem_irrefl (0 : M) (h ▸ this)
  have h12 : (2 : M) ≠ 1 := fun h => by
    have : (1 : M) ∈ (2 : M) := (mem_two_iff 1).2 (.inr rfl)
    exact mem_irrefl (1 : M) (h ▸ this)
  obtain ⟨h, hh, hhr⟩ := exists_graph (X := (ω : M)) (Y := (ω : M) ^ (ω : M))
    (fun n => if n = 0 then a else if n = 1 then b else c)
    (by
      change ℒₛₑₜ-relation (fun y n : M => y = if n = 0 then a else if n = 1 then b else c)
      simp only [eq_ite_iff]
      clear * -; definability)
    fun n _ => by split_ifs <;> assumption
  have hval : ∀ n ∈ (ω : M), h ‘ n = if n = 0 then a else if n = 1 then b else c := fun n hn =>
    value_eq hh ((hhr _ _).2 ⟨hn, rfl⟩)
  obtain ⟨z, hz, hzn⟩ := exists_code hj hh
  refine ⟨z, hz, ?_, ?_, ?_⟩
  · rw [hzn 0 zero_mem_ω, hval 0 zero_mem_ω]; simp
  · rw [hzn 1 one_mem_ω, hval 1 one_mem_ω]; simp
  · rw [hzn 2 two_mem_ω, hval 2 two_mem_ω]; simp [h02, h12]

/-! ### Images of the set of reals -/

/-- `X` is contained in the range of a function whose arguments are reals. -/
def IsRealImage (X : M) : Prop :=
  ∃ g : M, IsFunction g ∧ domain g ⊆ (ω : M) ^ (ω : M) ∧ X ⊆ range g

lemma IsRealImage.mono {X Y : M} (h : IsRealImage Y) (hXY : X ⊆ Y) : IsRealImage X := by
  obtain ⟨g, hg, hd, hr⟩ := h
  exact ⟨g, hg, hd, subset_trans hXY hr⟩

/-- A definable partial function from the reals onto `X` gives a function in `M`. -/
lemma IsRealImage.of_rel {X : M} (Q : M → M → Prop) (hQ : ℒₛₑₜ-relation Q)
    (hfun : ∀ z ∈ (ω : M) ^ (ω : M), ∀ y y', Q z y → Q z y' → y = y')
    (hX : ∀ y ∈ X, ∃ z ∈ (ω : M) ^ (ω : M), Q z y) : IsRealImage X := by
  obtain ⟨g, hg⟩ := separation_exists (((ω : M) ^ (ω : M) : M) ×ˢ X)
    (fun p => ∃ z y, p = ⟨z, y⟩ₖ ∧ Q z y) (by clear * - hQ; definability)
  have hg' : ∀ z y, ⟨z, y⟩ₖ ∈ g ↔ z ∈ (ω : M) ^ (ω : M) ∧ y ∈ X ∧ Q z y := fun z y => by
    rw [hg, kpair_mem_iff, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, fun h => ⟨z, y, rfl, h⟩⟩
    rintro ⟨z', y', h, hq⟩
    obtain ⟨rfl, rfl⟩ := kpair_iff.1 h
    exact hq
  refine ⟨g, isFunction_iff.2 (mem_function.intro (fun p hp => ?_) fun z hz => ?_), ?_, ?_⟩
  · obtain ⟨z, -, y, -, rfl⟩ := mem_prod_iff.1 ((hg p).1 hp).1
    exact kpair_mem_iff.2 ⟨mem_domain_of_kpair_mem hp, mem_range_of_kpair_mem hp⟩
  · obtain ⟨y, hy⟩ := mem_domain_iff.1 hz
    obtain ⟨hzR, -, hq⟩ := (hg' _ _).1 hy
    exact ⟨y, hy, fun y' hy' => hfun z hzR y' y ((hg' _ _).1 hy').2.2 hq⟩
  · intro z hz
    obtain ⟨y, hy⟩ := mem_domain_iff.1 hz
    exact ((hg' _ _).1 hy).1
  · intro y hy
    obtain ⟨z, hz, hq⟩ := hX y hy
    exact mem_range_of_kpair_mem ((hg' z y).2 ⟨hz, hy, hq⟩)

lemma isRealImage_reals : IsRealImage ((ω : M) ^ (ω : M)) :=
  .of_rel (fun z y => y = z) (by definability) (fun _ _ _ _ h h' => h.trans h'.symm)
    fun y hy => ⟨y, hy, rfl⟩

lemma isRealImage_omega : IsRealImage (ω : M) := by
  obtain ⟨d, -, c, hc, hdc⟩ := exists_coding (M := M)
  refine .of_rel (fun z y => y = z ‘ 0) (by definability) (fun _ _ _ _ h h' => h.trans h'.symm)
    fun n hn => ?_
  obtain ⟨z, hz, hzr⟩ := exists_graph (X := (ω : M)) (Y := (ω : M)) (fun _ => n) (by definability)
    fun _ _ => hn
  exact ⟨z, hz, (value_eq hz ((hzr _ _).2 ⟨zero_mem_ω, rfl⟩)).symm⟩

lemma isRealImage_singleton (a : M) : IsRealImage ({a} : M) := by
  refine .of_rel (fun _ y => y = a) (by definability) (fun _ _ _ _ h h' => h.trans h'.symm)
    fun y hy => ?_
  exact ⟨identity ω, identity_mem_function ω, by simpa using hy⟩

/-- The image of two images of the reals under a definable operation. -/
lemma IsRealImage.image₂ {X Y Z : M} (hX : IsRealImage X) (hY : IsRealImage Y) (F : M → M → M)
    (hF : ℒₛₑₜ-function₂ F) (hZ : ∀ z ∈ Z, ∃ x ∈ X, ∃ y ∈ Y, z = F x y) : IsRealImage Z := by
  obtain ⟨j, hj⟩ := exists_coding_seq (M := M)
  obtain ⟨g, hg, hgd, hgr⟩ := hX
  obtain ⟨h, hh, hhd, hhr⟩ := hY
  refine .of_rel (fun r z => ∃ x y, ⟨nth j r 0, x⟩ₖ ∈ g ∧ ⟨nth j r 1, y⟩ₖ ∈ h ∧ z = F x y)
    (by clear * - hF; definability) ?_ fun z hz => ?_
  · rintro r - z z' ⟨x, y, hx, hy, rfl⟩ ⟨x', y', hx', hy', rfl⟩
    rw [IsFunction.unique hx hx', IsFunction.unique hy hy']
  · obtain ⟨x, hx, y, hy, rfl⟩ := hZ z hz
    obtain ⟨a, ha⟩ := mem_range_iff.1 (hgr x hx)
    obtain ⟨b, hb⟩ := mem_range_iff.1 (hhr y hy)
    obtain ⟨r, hr, h₀, h₁, -⟩ := exists_code₃ hj (hgd a (mem_domain_of_kpair_mem ha))
      (hhd b (mem_domain_of_kpair_mem hb)) (hhd b (mem_domain_of_kpair_mem hb))
    exact ⟨r, hr, x, y, by rwa [h₀], by rwa [h₁], rfl⟩

lemma IsRealImage.union {X Y : M} (hX : IsRealImage X) (hY : IsRealImage Y) :
    IsRealImage (X ∪ Y) := by
  classical
  -- the third real coded by `r` decides between `X` and `Y`
  obtain ⟨j, hj⟩ := exists_coding_seq (M := M)
  obtain ⟨g, hg, hgd, hgr⟩ := hX
  obtain ⟨h, hh, hhd, hhr⟩ := hY
  let i : M := identity ω
  have hi : i ∈ (ω : M) ^ (ω : M) := identity_mem_function ω
  obtain ⟨o, ho, hor⟩ := exists_graph (X := (ω : M)) (Y := (ω : M)) (fun _ => 0) (by definability)
    fun _ _ => zero_mem_ω
  have hoi : o ≠ i := fun e => by
    have h1 : (⟨1, 1⟩ₖ : M) ∈ o := by rw [e]; simp [i]
    exact one_ne_zero ((hor _ _).1 h1).2
  refine .of_rel (fun r y => (nth j r 1 = i ∧ ⟨nth j r 0, y⟩ₖ ∈ g) ∨
    (nth j r 1 = o ∧ ⟨nth j r 0, y⟩ₖ ∈ h)) (by clear * -; definability) ?_ fun y hy => ?_
  · rintro r - y y' (⟨e, hy⟩ | ⟨e, hy⟩) (⟨e', hy'⟩ | ⟨e', hy'⟩)
    · exact IsFunction.unique hy hy'
    · exact absurd (e'.symm.trans e) hoi
    · exact absurd (e.symm.trans e') hoi
    · exact IsFunction.unique hy hy'
  · rcases mem_union_iff.1 hy with hy | hy
    · obtain ⟨a, ha⟩ := mem_range_iff.1 (hgr y hy)
      obtain ⟨r, hr, h₀, h₁, -⟩ := exists_code₃ hj (hgd a (mem_domain_of_kpair_mem ha)) hi hi
      exact ⟨r, hr, .inl ⟨h₁, by rwa [h₀]⟩⟩
    · obtain ⟨a, ha⟩ := mem_range_iff.1 (hhr y hy)
      obtain ⟨r, hr, h₀, h₁, -⟩ := exists_code₃ hj (hhd a (mem_domain_of_kpair_mem ha)) ho hi
      exact ⟨r, hr, .inr ⟨h₁, by rwa [h₀]⟩⟩

/-- The transitive closure of `{D, ℝ}` is an image of `ℝ`, for every `D ⊆ ℝ`. -/
theorem isRealImage_transClosure {D : M} (hD : D ⊆ (ω : M) ^ (ω : M)) :
    IsRealImage (TransitiveClosure.transClosure ({D, (ω : M) ^ (ω : M)} : M)) := by
  -- it is contained in the union of `{D}`, `{ℝ}`, `ℝ`, `ω`, `ω × ω` and `{{n, m} : n, m ∈ ω}`
  obtain ⟨P, hP⟩ := opImage_exists (doubleton : M → M → M) (by definability) ω
  have h : IsRealImage (({D} : M) ∪ (({(ω : M) ^ (ω : M)} : M) ∪
      (((ω : M) ^ (ω : M)) ∪ ((ω : M) ∪ (((ω : M) ×ˢ (ω : M)) ∪ P))))) := by
    refine (isRealImage_singleton _).union ((isRealImage_singleton _).union
      (isRealImage_reals.union (isRealImage_omega.union (.union ?_ ?_))))
    · refine isRealImage_omega.image₂ isRealImage_omega (fun x y => ⟨x, y⟩ₖ) (by definability)
        fun z hz => ?_
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.1 hz
      exact ⟨x, hx, y, hy, rfl⟩
    · exact isRealImage_omega.image₂ isRealImage_omega doubleton (by definability)
        fun z hz => (hP z).1 hz
  refine h.mono (transClosure_subset (fun x hx => ?_) ⟨fun x hx y hy => ?_⟩)
  · rcases (by simpa using hx : x = D ∨ x = (ω : M) ^ (ω : M)) with rfl | rfl <;> simp
  · simp only [mem_union_iff, mem_singleton_iff, hP] at hx ⊢
    rcases hx with rfl | rfl | hx | hx | hx | ⟨n, hn, m, hm, rfl⟩
    · exact .inr (.inr (.inl (hD y hy)))
    · exact .inr (.inr (.inl hy))
    · exact .inr (.inr (.inr (.inr (.inl (subset_prod_of_mem_function hx y hy)))))
    · exact .inr (.inr (.inr (.inl (subset_omega_of_mem x hx y hy))))
    · obtain ⟨n, hn, m, hm, rfl⟩ := mem_prod_iff.1 hx
      refine .inr (.inr (.inr (.inr (.inr ?_))))
      rw [kpair_eq_doubleton] at hy
      rcases mem_doubleton_iff.1 hy with rfl | rfl
      · exact ⟨n, hn, n, hn, rfl⟩
      · exact ⟨n, hn, m, hm, rfl⟩
    · refine .inr (.inr (.inr (.inl ?_)))
      rcases mem_doubleton_iff.1 hy with rfl | rfl <;> assumption

end ADPlus
