import ADPlus.InnerGames

/-!
# Wadge reducibility

`WadgeLE R A B`: the set `A` of reals is the preimage of `B` under a continuous function. Everything
takes place in an arbitrary model `M` of ZF, and no determinacy is used in this file.

A continuous function is determined by a subset of the countable set `ω^{<ω} × ω × ω`
(`exists_modulus`), and hence by a real. There are two consequences.

* The sets reducible to a fixed set form an image of the set of reals (`isRealImage_wle`).
* Let `K` be a transitive class that satisfies ZF and contains all reals of `M`. If `C` belongs to
  `K`, the sets reducible to `C` are the same in `K` and in `M` (`Inner.wle_iff`).
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M]

/-- `A ≤ B` in the Wadge order: `A` is the preimage of `B` under a continuous function from the set
`R` of reals to itself. -/
def WadgeLE (R A B : M) : Prop :=
  ∃ f, IsFunc f R R ∧ IsCont f R ∧ ∀ x, x ε A ↔ x ε R ∧ ∃ y, App f x y ∧ y ε B

section reducibility

variable [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Continuity of a function on the reals, for the Foundation library. -/
def Cont (f : M) : Prop := ∀ p ∈ (ω : M) ^ (ω : M), ∀ n ∈ (ω : M), ∃ k ∈ (ω : M),
  ∀ q ∈ (ω : M) ^ (ω : M), q ↾ k = p ↾ k → (f ‘ q) ‘ n = (f ‘ p) ‘ n

instance Cont.definable : ℒₛₑₜ-predicate[M] Cont := by unfold Cont; definability

lemma restrict_eq_iff {p q k : M} (hp : p ∈ (ω : M) ^ (ω : M)) (hq : q ∈ (ω : M) ^ (ω : M))
    (hk : k ∈ (ω : M)) : q ↾ k = p ↾ k ↔ ∀ i ∈ k, q ‘ i = p ‘ i := by
  constructor
  · intro h i hi
    rw [← value_restrict hq hk hi, h, value_restrict hp hk hi]
  · intro h
    refine function_ext (restrict_mem_function hq hk) (restrict_mem_function hp hk)
      fun i hi y _ hy => ?_
    have hiω := subset_omega_of_mem k hk i hi
    obtain ⟨hy, -⟩ := kpair_mem_restrict_iff.1 hy
    refine kpair_mem_restrict_iff.2 ⟨?_, hi⟩
    rw [← value_eq hq hy, h i hi]
    exact kpair_value_mem hp hiω

lemma isCont_iff {f : M} (hf : f ∈ ((ω : M) ^ (ω : M)) ^ ((ω : M) ^ (ω : M))) :
    IsCont f ((ω : M) ^ (ω : M)) ↔ Cont f := by
  have hv : ∀ p ∈ (ω : M) ^ (ω : M), f ‘ p ∈ (ω : M) ^ (ω : M) := fun p hp => value_mem hf hp
  constructor
  · intro h p hp n hn
    obtain ⟨k, hk, hkq⟩ := h ω p n (isOmega_iff.2 rfl) hp hn
    refine ⟨k, hk, fun q hq hqp => ?_⟩
    have := (hkq q hq (fun i y hi => ?_) (f ‘ p) (f ‘ q) ((f ‘ p) ‘ n)
      (app_iff.2 (kpair_value_mem hf hp)) (app_iff.2 (kpair_value_mem hf hq))).1
      (app_iff.2 (kpair_value_mem (hv p hp) hn))
    · exact value_eq (hv q hq) (app_iff.1 this)
    · have hiω := subset_omega_of_mem k hk i hi
      have hqi := (restrict_eq_iff hp hq hk).1 hqp i hi
      rw [app_iff, app_iff]
      constructor
      · intro h; rw [← value_eq hp h, ← hqi]; exact kpair_value_mem hq hiω
      · intro h; rw [← value_eq hq h, hqi]; exact kpair_value_mem hp hiω
  · intro h w p n hw hp hn
    obtain rfl := isOmega_iff.1 hw
    obtain ⟨k, hk, hkq⟩ := h p hp n hn
    refine ⟨k, hk, fun q hq hqp x x' m hx hx' => ?_⟩
    obtain rfl := value_eq hf (app_iff.1 hx)
    obtain rfl := value_eq hf (app_iff.1 hx')
    have hqk : q ↾ k = p ↾ k := (restrict_eq_iff hp hq hk).2 fun i hi => by
      have hiω := subset_omega_of_mem k hk i hi
      exact value_eq hq (app_iff.1 ((hqp i _ hi).1 (app_iff.2 (kpair_value_mem hp hiω))))
    have hfn := hkq q hq hqk
    rw [app_iff, app_iff]
    constructor
    · intro h; rw [← value_eq (hv p hp) h, ← hfn]; exact kpair_value_mem (hv q hq) hn
    · intro h; rw [← value_eq (hv q hq) h, hfn]; exact kpair_value_mem (hv p hp) hn

lemma wadgeLE_iff {A B : M} : WadgeLE ((ω : M) ^ (ω : M)) A B ↔
    ∃ f ∈ ((ω : M) ^ (ω : M)) ^ ((ω : M) ^ (ω : M)), Cont f ∧
      ∀ x, x ∈ A ↔ x ∈ (ω : M) ^ (ω : M) ∧ f ‘ x ∈ B := by
  unfold WadgeLE
  refine exists_congr fun f => ?_
  rw [isFunc_iff]
  refine and_congr_right fun hf => ?_
  rw [isCont_iff hf]
  refine and_congr_right fun _ => forall_congr' fun x => iff_congr Iff.rfl
    (and_congr_right fun hx => ?_)
  constructor
  · rintro ⟨y, hy, hyB⟩; rwa [value_eq hf (app_iff.1 hy)]
  · intro h; exact ⟨_, app_iff.2 (kpair_value_mem hf hx), h⟩

/-! ### Composition -/

/-- A continuous function depends on finitely many digits also for a finite number of values. -/
lemma Cont.finite {f p : M} (hf : f ∈ ((ω : M) ^ (ω : M)) ^ ((ω : M) ^ (ω : M))) (hc : Cont f)
    (hp : p ∈ (ω : M) ^ (ω : M)) : ∀ n ∈ (ω : M), ∃ k ∈ (ω : M),
      ∀ q ∈ (ω : M) ^ (ω : M), q ↾ k = p ↾ k → (f ‘ q) ↾ n = (f ‘ p) ↾ n := by
  apply naturalNumber_induction
  · clear * -; definability
  · exact ⟨0, zero_mem_ω, fun q _ _ => by simp [zero_def]⟩
  · intro n hn ⟨k, hk, ih⟩
    obtain ⟨l, hl, hl'⟩ := hc p hp n hn
    have hko : IsOrdinal k := IsOrdinal.nat hk
    have hlo : IsOrdinal l := IsOrdinal.nat hl
    have key : ∀ q ∈ (ω : M) ^ (ω : M), q ↾ k = p ↾ k → q ↾ l = p ↾ l →
        (f ‘ q) ↾ (succ n) = (f ‘ p) ↾ (succ n) := fun q hq h₁ h₂ => by
      rw [restrict_succ_eq (value_mem hf hq) hn, restrict_succ_eq (value_mem hf hp) hn,
        ih q hq h₁, hl' q hq h₂]
    rcases IsOrdinal.subset_or_supset k l with h | h
    · refine ⟨l, hl, fun q hq hql => key q hq ?_ hql⟩
      rw [← restrict_restrict_of_subset h, hql, restrict_restrict_of_subset h]
    · refine ⟨k, hk, fun q hq hqk => key q hq hqk ?_⟩
      rw [← restrict_restrict_of_subset h, hqk, restrict_restrict_of_subset h]

lemma Cont.comp {f g : M} (hf : f ∈ ((ω : M) ^ (ω : M)) ^ ((ω : M) ^ (ω : M)))
    (hg : g ∈ ((ω : M) ^ (ω : M)) ^ ((ω : M) ^ (ω : M))) (hcf : Cont f) (hcg : Cont g) :
    Cont (compose f g) := by
  intro p hp n hn
  obtain ⟨k, hk, hk'⟩ := hcg (f ‘ p) (value_mem hf hp) n hn
  obtain ⟨l, hl, hl'⟩ := hcf.finite hf hp k hk
  refine ⟨l, hl, fun q hq hqp => ?_⟩
  rw [value_compose hf hg hq, value_compose hf hg hp]
  exact hk' _ (value_mem hf hq) (hl' q hq hqp)

/-- The Wadge order, for the Foundation library. -/
def WLE (A B : M) : Prop := WadgeLE ((ω : M) ^ (ω : M)) A B

lemma WLE.trans {A B C : M} (h : WLE A B) (h' : WLE B C) : WLE A C := by
  obtain ⟨f, hf, hcf, hA⟩ := wadgeLE_iff.1 h
  obtain ⟨g, hg, hcg, hB⟩ := wadgeLE_iff.1 h'
  refine wadgeLE_iff.2 ⟨compose f g, compose_function hf hg, hcf.comp hf hg hcg, fun x => ?_⟩
  rw [hA]
  refine and_congr_right fun hx => ?_
  rw [hB, value_compose hf hg hx]
  exact and_iff_right (value_mem hf hx)

lemma WLE.refl {A : M} (hA : A ⊆ (ω : M) ^ (ω : M)) : WLE A A := by
  have hid := identity_mem_function ((ω : M) ^ (ω : M))
  have hv : ∀ x ∈ (ω : M) ^ (ω : M), (identity ((ω : M) ^ (ω : M))) ‘ x = x := fun x hx =>
    value_eq hid (kpair_mem_identity_iff.2 ⟨hx, rfl⟩)
  refine wadgeLE_iff.2 ⟨_, hid, fun p hp n hn => ⟨succ n, ω_succ_closed hn, fun q hq h => ?_⟩,
    fun x => ⟨fun hx => ⟨hA x hx, by rwa [hv x (hA x hx)]⟩, fun ⟨hx, h⟩ => by rwa [hv x hx] at h⟩⟩
  rw [hv q hq, hv p hp]
  exact (restrict_eq_iff hp hq (ω_succ_closed hn)).1 h n (mem_succ_self n)

lemma WLE.compl {A B : M} (h : WLE A B) :
    WLE (((ω : M) ^ (ω : M)) \ A) (((ω : M) ^ (ω : M)) \ B) := by
  obtain ⟨f, hf, hc, hA⟩ := wadgeLE_iff.1 h
  refine wadgeLE_iff.2 ⟨f, hf, hc, fun x => ?_⟩
  rw [mem_sdiff_iff, mem_sdiff_iff, hA]
  constructor
  · rintro ⟨hx, h⟩; exact ⟨hx, value_mem hf hx, fun h' => h ⟨hx, h'⟩⟩
  · rintro ⟨hx, -, h⟩; exact ⟨hx, fun h' => h h'.2⟩

lemma WLE.subset {A B : M} (h : WLE A B) : A ⊆ (ω : M) ^ (ω : M) := fun x hx => by
  obtain ⟨f, -, -, hA⟩ := wadgeLE_iff.1 h
  exact ((hA x).1 hx).1

/-! ### Countable codes for continuous functions -/

/-- The countable set to which the codes of continuous functions belong as subsets: triples
`⟨u, ⟨n, m⟩⟩` with `u ∈ ω^{<ω}` and `n, m ∈ ω`. -/
noncomputable def modSet : M := finSeq (ω : M) ×ˢ ((ω : M) ×ˢ (ω : M))

/-- `S` forces `y` as the value at `x`: for each `n` some initial segment `u` of `x` has
`⟨u, ⟨n, y(n)⟩⟩ ∈ S`. -/
def Forces (S x y : M) : Prop := ∀ n ∈ (ω : M), ∃ k ∈ (ω : M), ⟨x ↾ k, ⟨n, y ‘ n⟩ₖ⟩ₖ ∈ S

instance Forces.definable : ℒₛₑₜ-relation₃[M] Forces := by unfold Forces; definability

/-- The code of a continuous function `f`: the triples `⟨u, ⟨n, m⟩⟩` such that `f(x)(n) = m` for all
`x` extending `u`. -/
lemma exists_modulus (f : M) : ∃ S : M, ∀ p, p ∈ S ↔ p ∈ (modSet : M) ∧ ∃ u n m,
    p = ⟨u, ⟨n, m⟩ₖ⟩ₖ ∧ ∀ x ∈ (ω : M) ^ (ω : M), x ↾ (domain u) = u → (f ‘ x) ‘ n = m :=
  separation_exists _ _ (by definability)

lemma forces_modulus_iff {f S x y : M} (hf : f ∈ ((ω : M) ^ (ω : M)) ^ ((ω : M) ^ (ω : M)))
    (hc : Cont f) (hS : ∀ p, p ∈ S ↔ p ∈ (modSet : M) ∧ ∃ u n m, p = ⟨u, ⟨n, m⟩ₖ⟩ₖ ∧
      ∀ x ∈ (ω : M) ^ (ω : M), x ↾ (domain u) = u → (f ‘ x) ‘ n = m)
    (hx : x ∈ (ω : M) ^ (ω : M)) (hy : y ∈ (ω : M) ^ (ω : M)) : Forces S x y ↔ y = f ‘ x := by
  have hfx := value_mem hf hx
  constructor
  · intro h
    refine play_ext hy hfx fun n hn => ?_
    obtain ⟨k, hk, hkS⟩ := h n hn
    obtain ⟨-, u, n', m, h₁, hu⟩ := (hS _).1 hkS
    obtain ⟨rfl, h₂⟩ := kpair_iff.1 h₁
    obtain ⟨rfl, rfl⟩ := kpair_iff.1 h₂
    exact (hu x hx (by rw [domain_restrict_of_play hx hk])).symm
  · rintro rfl n hn
    obtain ⟨k, hk, hk'⟩ := hc x hx n hn
    refine ⟨k, hk, (hS _).2 ⟨?_, _, _, _, rfl, fun q hq h => ?_⟩⟩
    · simp only [modSet, kpair_mem_iff]
      exact ⟨restrict_mem_finSeq hx hk, hn, value_mem hfx hn⟩
    · rw [domain_restrict_of_play hx hk] at h
      exact hk' q hq h

/-- The set reducible to `C` by the function with code `S`. -/
noncomputable def pre (S C : M) : M :=
  {x ∈ (ω : M) ^ (ω : M) ; ∃ y ∈ (ω : M) ^ (ω : M), Forces S x y ∧ y ∈ C}

lemma mem_pre_iff {S C x : M} : x ∈ pre S C ↔ x ∈ (ω : M) ^ (ω : M) ∧
    ∃ y ∈ (ω : M) ^ (ω : M), Forces S x y ∧ y ∈ C := by simp only [pre, mem_sep_iff]

instance pre_definable : ℒₛₑₜ-function₂[M] pre := by
  have : ℒₛₑₜ-relation₃[M] (fun a S C => ∀ x, x ∈ a ↔ x ∈ (ω : M) ^ (ω : M) ∧
      ∃ y ∈ (ω : M) ^ (ω : M), Forces S x y ∧ y ∈ C) := by definability
  refine this.of_iff fun v => ?_
  simp only [mem_ext_iff (x := v 0), mem_pre_iff]
  exact Iff.rfl

/-- Every set reducible to `C` is `pre S C` for some `S ⊆ ω^{<ω} × ω × ω`. -/
lemma WLE.exists_pre {A C : M} (h : WLE A C) : ∃ S ⊆ (modSet : M), A = pre S C := by
  obtain ⟨f, hf, hc, hA⟩ := wadgeLE_iff.1 h
  obtain ⟨S, hS⟩ := exists_modulus f
  refine ⟨S, fun p hp => ((hS p).1 hp).1, ?_⟩
  ext x
  rw [hA, mem_pre_iff]
  refine and_congr_right fun hx => ⟨fun h => ?_, ?_⟩
  · exact ⟨_, value_mem hf hx, (forces_modulus_iff hf hc hS hx (value_mem hf hx)).2 rfl, h⟩
  · rintro ⟨y, hy, hF, hyC⟩
    exact (forces_modulus_iff hf hc hS hx hy).1 hF ▸ hyC

/-! ### Countable sets -/

/-- `e` is a partial function on `ω` taking every element of `A` as a value. -/
def IsEnum (e A : M) : Prop :=
  (∀ u a b, ⟨u, a⟩ₖ ∈ e → ⟨u, b⟩ₖ ∈ e → a = b) ∧ ∀ a ∈ A, ∃ u ∈ (ω : M), ⟨u, a⟩ₖ ∈ e

lemma isEnum_omega : IsEnum (identity (ω : M)) (ω : M) :=
  ⟨fun _ _ _ ha hb => (kpair_mem_identity_iff.1 ha).2.symm.trans (kpair_mem_identity_iff.1 hb).2,
    fun a ha => ⟨a, ha, kpair_mem_identity_iff.2 ⟨ha, rfl⟩⟩⟩

lemma exists_isEnum_prod {A B : M} (hA : ∃ e : M, IsEnum e A) (hB : ∃ e : M, IsEnum e B) :
    ∃ e : M, IsEnum e (A ×ˢ B) := by
  obtain ⟨j, hj⟩ := exists_coding_seq (M := M)
  obtain ⟨e, he, heA⟩ := hA
  obtain ⟨e', he', heB⟩ := hB
  obtain ⟨g, hg⟩ := separation_exists ((ω : M) ×ˢ (A ×ˢ B)) (fun p => ∃ n ∈ (ω : M), ∃ m ∈ (ω : M),
    ∃ a b, p = ⟨(j ‘ n) ‘ m, ⟨a, b⟩ₖ⟩ₖ ∧ ⟨n, a⟩ₖ ∈ e ∧ ⟨m, b⟩ₖ ∈ e') (by clear * -; definability)
  refine ⟨g, fun u c d hc hd => ?_, fun c hc => ?_⟩
  · obtain ⟨-, n, hn, m, hm, a, b, h, ha, hb⟩ := (hg _).1 hc
    obtain ⟨-, n', hn', m', hm', a', b', h', ha', hb'⟩ := (hg _).1 hd
    obtain ⟨h₁, rfl⟩ := kpair_iff.1 h
    obtain ⟨h₂, rfl⟩ := kpair_iff.1 h'
    obtain ⟨rfl, rfl⟩ := hj.2 n hn n' hn' m hm m' hm' (h₁.symm.trans h₂)
    rw [he n a a' ha ha', he' m b b' hb hb']
  · obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.1 hc
    obtain ⟨n, hn, hna⟩ := heA a ha
    obtain ⟨m, hm, hmb⟩ := heB b hb
    have hω : (j ‘ n) ‘ m ∈ (ω : M) := value_mem (value_mem hj.1 hn) hm
    exact ⟨_, hω, (hg _).2 ⟨by simp [hω, ha, hb], n, hn, m, hm, a, b, rfl, hna, hmb⟩⟩

lemma exists_isEnum_modSet : ∃ e : M, IsEnum e (modSet : M) :=
  exists_isEnum_prod exists_enumeration
    (exists_isEnum_prod ⟨_, isEnum_omega⟩ ⟨_, isEnum_omega⟩)

/-- The subset of `A` coded by the real `r`, relative to an enumeration `e` of `A`. -/
noncomputable def subsetOf (e A r : M) : M := {a ∈ A ; ∃ u ∈ (ω : M), ⟨u, a⟩ₖ ∈ e ∧ r ‘ u = 1}

lemma mem_subsetOf_iff {e A r a : M} :
    a ∈ subsetOf e A r ↔ a ∈ A ∧ ∃ u ∈ (ω : M), ⟨u, a⟩ₖ ∈ e ∧ r ‘ u = 1 := by
  simp only [subsetOf, mem_sep_iff]

instance subsetOf_definable : ℒₛₑₜ-function₃[M] subsetOf := by
  have : ℒₛₑₜ-relation₄[M] (fun s e A r => ∀ a, a ∈ s ↔ a ∈ A ∧ ∃ u ∈ (ω : M), ⟨u, a⟩ₖ ∈ e ∧
      r ‘ u = 1) := by definability
  refine this.of_iff fun v => ?_
  simp only [mem_ext_iff (x := v 0), mem_subsetOf_iff]
  exact Iff.rfl

/-- Every subset of a countable set is coded by a real. -/
lemma exists_subsetOf {e A S : M} (he : IsEnum e A) (hS : S ⊆ A) :
    ∃ r ∈ (ω : M) ^ (ω : M), S = subsetOf e A r := by
  classical
  obtain ⟨r, hr, hrr⟩ := exists_graph (X := (ω : M)) (Y := (ω : M))
    (fun u => if ∃ a ∈ S, ⟨u, a⟩ₖ ∈ e then 1 else 0)
    (by
      change ℒₛₑₜ-relation (fun y u : M => y = if ∃ a ∈ S, ⟨u, a⟩ₖ ∈ e then 1 else 0)
      simp only [eq_ite_iff]
      clear * -; definability)
    fun u _ => by split_ifs <;> simp
  refine ⟨r, hr, ?_⟩
  ext a
  rw [mem_subsetOf_iff]
  constructor
  · intro ha
    obtain ⟨u, hu, hua⟩ := he.2 a (hS a ha)
    refine ⟨hS a ha, u, hu, hua, value_eq hr ((hrr _ _).2 ⟨hu, ?_⟩)⟩
    rw [ite_eq_left ⟨a, ha, hua⟩]
  · rintro ⟨-, u, hu, hua, h⟩
    have h' := ((hrr _ _).1 (kpair_value_mem hr hu)).2
    rw [h] at h'
    split_ifs at h' with hex
    · obtain ⟨b, hb, hub⟩ := hex
      exact he.1 u b a hub hua ▸ hb
    · exact absurd h' one_ne_zero

/-- The sets of reals reducible to `C` form an image of the set of reals. -/
lemma isRealImage_wle (C : M) {X : M} (hX : ∀ A ∈ X, WLE A C) : IsRealImage X := by
  obtain ⟨e, he⟩ := exists_isEnum_modSet (M := M)
  refine .of_rel (fun r A => A = pre (subsetOf e modSet r) C) (by clear * -; definability)
    (fun _ _ _ _ h h' => h.trans h'.symm) fun A hA => ?_
  obtain ⟨S, hS, rfl⟩ := (hX A hA).exists_pre
  obtain ⟨r, hr, rfl⟩ := exists_subsetOf he hS
  exact ⟨r, hr, rfl⟩

end reducibility

/-! ### Absoluteness -/

namespace Inner

variable {K : Set M} [hK : IsTransClass K]
variable [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Nonempty (Inner K)] [(Inner K)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[simp] lemma val_value' (f x : Inner K) : (f ‘ x).val = f.val ‘ x.val := by
  have key : ∀ z : M, z ∈ f.val ‘ x.val ↔ ∃ y, z ∈ y ∧ ⟨x.val, y⟩ₖ ∈ f.val := fun z => by
    simp only [value, mem_sep_iff, mem_sUnion_iff, and_iff_right_iff_imp]
    rintro ⟨y, hz, hy⟩; exact ⟨y, mem_range_of_kpair_mem hy, hz⟩
  have key' : ∀ z : Inner K, z ∈ f ‘ x ↔ ∃ y, z ∈ y ∧ ⟨x, y⟩ₖ ∈ f := fun z => by
    simp only [value, mem_sep_iff, mem_sUnion_iff, and_iff_right_iff_imp]
    rintro ⟨y, hz, hy⟩; exact ⟨y, mem_range_of_kpair_mem hy, hz⟩
  refine val_eq_of (fun z => ?_) fun z hz => ?_
  · rw [key, key']
    constructor
    · rintro ⟨y, hz, hy⟩; exact ⟨y.val, mem_iff.1 hz, kpair_mem_iff'.1 hy⟩
    · rintro ⟨y, hz, hy⟩
      exact ⟨⟨y, (of_kpair (f.mem_of_mem_val hy)).2⟩, mem_iff.2 hz, kpair_mem_iff'.2 hy⟩
  · obtain ⟨y, hz, hy⟩ := (key z).1 hz
    exact IsTransClass.trans (of_kpair (f.mem_of_mem_val hy)).2 hz

omit hK [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Nonempty (Inner K)] [(Inner K)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
  [setLang.Structure M] in
lemma exists_val {x : M} (hx : x ∈ K) : ∃ x' : Inner K, x'.val = x := ⟨⟨x, hx⟩, rfl⟩

omit [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Nonempty (Inner K)] [(Inner K)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
/-- Quantification over the elements of a set of `K` is the same in `K` and `M`. -/
lemma forall_mem_iff {X : Inner K} {P : M → Prop} :
    (∀ x ∈ X, P x.val) ↔ ∀ x ∈ X.val, P x :=
  ⟨fun h x hx => h ⟨x, X.mem_of_mem_val hx⟩ (mem_iff.2 hx), fun h x hx => h x.val (mem_iff.1 hx)⟩

omit [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Nonempty (Inner K)] [(Inner K)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
lemma exists_mem_iff {X : Inner K} {P : M → Prop} :
    (∃ x ∈ X, P x.val) ↔ ∃ x ∈ X.val, P x :=
  ⟨fun ⟨x, hx, h⟩ => ⟨x.val, mem_iff.1 hx, h⟩,
    fun ⟨x, hx, h⟩ => ⟨⟨x, X.mem_of_mem_val hx⟩, mem_iff.2 hx, h⟩⟩

lemma isEnum_val {e A : Inner K} (h : IsEnum e A) : IsEnum e.val A.val := by
  refine ⟨fun u a b ha hb => ?_, fun a ha => ?_⟩
  · obtain ⟨u, rfl⟩ := exists_val (of_kpair (e.mem_of_mem_val ha)).1
    obtain ⟨a, rfl⟩ := exists_val (of_kpair (e.mem_of_mem_val ha)).2
    obtain ⟨b, rfl⟩ := exists_val (of_kpair (e.mem_of_mem_val hb)).2
    have ha' : ⟨u, a⟩ₖ ∈ e := kpair_mem_iff'.2 ha
    have hb' : ⟨u, b⟩ₖ ∈ e := kpair_mem_iff'.2 hb
    rw [h.1 u a b ha' hb']
  · obtain ⟨a, rfl⟩ := exists_val (A.mem_of_mem_val ha)
    obtain ⟨u, hu, hua⟩ := h.2 a (mem_iff.2 ha)
    exact ⟨u.val, mem_ω_iff.1 hu, kpair_mem_iff'.1 hua⟩

lemma val_subsetOf (e A r : Inner K) : (subsetOf e A r).val = subsetOf e.val A.val r.val := by
  refine val_eq_of (fun a => ?_) fun a ha => A.mem_of_mem_val (mem_subsetOf_iff.1 ha).1
  rw [mem_subsetOf_iff, mem_subsetOf_iff, mem_iff]
  refine and_congr_right fun _ => ?_
  rw [← val_ω (K := K), ← exists_mem_iff (P := fun u => ⟨u, a.val⟩ₖ ∈ e.val ∧ r.val ‘ u = 1)]
  simp only [kpair_mem_iff', ← val_inj, val_value', val_one]

/-- If `K` contains the reals of `M`, it contains every subset of `M` of a set countable in `K`. -/
theorem subset_mem (hreal : ∀ x ∈ (ω : M) ^ (ω : M), x ∈ K) {A : Inner K}
    (hA : ∃ e : Inner K, IsEnum e A) {S : M} (hS : S ⊆ A.val) : S ∈ K := by
  obtain ⟨e, he⟩ := hA
  obtain ⟨r, hr, rfl⟩ := exists_subsetOf (isEnum_val he) hS
  exact val_subsetOf e A ⟨r, hreal r hr⟩ ▸ property _

variable (hreal : ∀ x ∈ (ω : M) ^ (ω : M), x ∈ K)

include hreal

lemma val_modSet : (modSet : Inner K).val = modSet := by
  simp [modSet, val_finSeq hreal]

omit hreal in
lemma forces_iff' {S x y : Inner K} : Forces S x y ↔ Forces S.val x.val y.val := by
  unfold Forces
  rw [← val_ω (K := K), ← forall_mem_iff]
  refine forall₂_congr fun n _ => ?_
  rw [← exists_mem_iff (P := fun k => ⟨x.val ↾ k, ⟨n.val, y.val ‘ n.val⟩ₖ⟩ₖ ∈ S.val)]
  simp only [kpair_mem_iff', val_kpair, val_restrict, val_value']

lemma cont_iff' {f : Inner K} : Cont f ↔ Cont f.val := by
  unfold Cont
  rw [← val_reals hreal, ← val_ω (K := K), ← forall_mem_iff]
  refine forall₂_congr fun p _ => ?_
  rw [← forall_mem_iff (P := fun n => ∃ k ∈ (ω : Inner K).val, ∀ q ∈ _, _ → _)]
  refine forall₂_congr fun n _ => ?_
  rw [← exists_mem_iff (P := fun k => ∀ q ∈ _, _ → _)]
  refine exists_congr fun k => and_congr_right fun _ => ?_
  rw [← forall_mem_iff (P := fun q => _ → _)]
  refine forall₂_congr fun q _ => ?_
  simp only [← val_inj, val_restrict, val_value']

/-- **Wadge reducibility to an element of `K` is absolute**, and the sets reducible to it are in
`K`. -/
theorem wle_iff {A : M} {C : Inner K} : WLE A C.val ↔ ∃ A' : Inner K, A'.val = A ∧ WLE A' C := by
  have hRv := val_reals hreal
  constructor
  · intro h
    obtain ⟨f, hf, hc, hA⟩ := wadgeLE_iff.1 h
    obtain ⟨S, hS⟩ := exists_modulus f
    have hSK : S ∈ K := subset_mem hreal (exists_isEnum_modSet (M := Inner K))
      (by rw [val_modSet hreal]; exact fun p hp => ((hS p).1 hp).1)
    -- the graph of `f`, computed in `K` from its code
    obtain ⟨f', hf'⟩ := separation_exists (((ω : Inner K) ^ (ω : Inner K)) ×ˢ
      ((ω : Inner K) ^ (ω : Inner K))) (fun p => ∃ x y, p = ⟨x, y⟩ₖ ∧
        Forces (⟨S, hSK⟩ : Inner K) x y) (by clear * -; definability)
    have hff' : f'.val = f := by
      refine val_eq_of (fun p => ?_) fun p hp => ?_
      · rw [hf']
        constructor
        · rintro ⟨hp, x, y, rfl, hF⟩
          obtain ⟨hx, hy⟩ := kpair_mem_iff.1 hp
          have hx' : x.val ∈ (ω : M) ^ (ω : M) := hRv ▸ mem_iff.1 hx
          have hy' : y.val ∈ (ω : M) ^ (ω : M) := hRv ▸ mem_iff.1 hy
          rw [val_kpair, (forces_modulus_iff hf hc hS hx' hy').1 (forces_iff'.1 hF)]
          exact kpair_value_mem hf hx'
        · intro hp
          obtain ⟨x, hx, y, hy, hxy⟩ := mem_prod_iff.1 (subset_prod_of_mem_function hf _ hp)
          have hyv := value_eq hf (hxy ▸ hp)
          have hF := (forces_modulus_iff hf hc hS hx hy).2 hyv.symm
          let x' : Inner K := ⟨x, hreal x hx⟩
          let y' : Inner K := ⟨y, hreal y hy⟩
          have hp' : p = ⟨x', y'⟩ₖ := val_inj.1 (by simpa [x', y'] using hxy)
          refine ⟨hp' ▸ kpair_mem_iff.2 ⟨mem_iff.2 (hRv ▸ hx), mem_iff.2 (hRv ▸ hy)⟩,
            x', y', hp', ?_⟩
          exact forces_iff'.2 hF
      · obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.1 (subset_prod_of_mem_function hf _ hp)
        simpa using (⟨⟨x, hreal x hx⟩, ⟨y, hreal y hy⟩⟩ₖ : Inner K).property
    obtain ⟨A', hA'⟩ := separation_exists ((ω : Inner K) ^ (ω : Inner K)) (fun x => f' ‘ x ∈ C)
      (by clear * -; definability)
    have hAA' : A'.val = A := by
      refine val_eq_of (fun x => ?_) fun x hx => hreal x ((hA x).1 hx).1
      rw [hA', hA, mem_iff, mem_iff, hRv, val_value', hff']
    refine ⟨A', hAA', wadgeLE_iff.2 ⟨f', mem_function_iff'.2 ?_, (cont_iff' hreal).2 (hff' ▸ hc),
      hA'⟩⟩
    rw [hRv, hff']; exact hf
  · rintro ⟨A', rfl, h⟩
    obtain ⟨f, hf, hc, hA⟩ := wadgeLE_iff.1 h
    refine wadgeLE_iff.2 ⟨f.val, by rw [← hRv]; exact mem_function_iff'.1 hf,
      (cont_iff' hreal).1 hc, fun x => ?_⟩
    constructor
    · intro hx
      have := (hA ⟨x, A'.mem_of_mem_val hx⟩).1 (mem_iff.2 hx)
      rw [mem_iff, mem_iff, hRv, val_value'] at this
      exact this
    · rintro ⟨hx, h⟩
      refine mem_iff.1 ((hA ⟨x, hreal x hx⟩).2 ⟨mem_iff.2 (hRv ▸ hx), ?_⟩)
      rw [mem_iff, val_value']; exact h

end Inner

end ADPlus
