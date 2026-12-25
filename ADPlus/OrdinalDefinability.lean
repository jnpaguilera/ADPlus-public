import ADPlus.OrdinalPairing
import ADPlus.CutClass

/-!
# Ordinal definability

`enum p ξ`, for ordinals `ξ`, enumerates the sets obtained from `p`, the ordinals and the levels
`V_α` by the nine operations `IsOp`. It is defined by one transfinite recursion, uniformly in `p`.
The class `OD p` of its values contains every set that is definable in `M` from `p` and ordinals
(`OD.isDefClosed` with `IsDefClosed.mem_of_unique`), and it is the least class closed under
definability that contains `p` and the ordinals (`OD.least`). It is wellordered by the least index.

`RealOD q` is the class of sets definable from `q`, ordinals and a real. If a coding of pairs of
reals by reals is definable from `q`, this class is closed under definability as well
(`RealOD.isDefClosed`).

This replaces the usual definition by satisfaction in the levels `V_α`; internal formulas are not
used, so that nonstandard natural numbers cause no difficulty.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {K : Set M} {k : ℕ}

/-! ### Numerals -/
/-- The standard numerals of `M`. -/
noncomputable def num : ℕ → M | 0 => ∅ | n + 1 => succ (num n)

lemma num_mem_ω : ∀ n : ℕ, (num n : M) ∈ (ω : M)
  | 0 => zero_mem_ω
  | n + 1 => ω_succ_closed (num_mem_ω n)

lemma num_ordinal (n : ℕ) : IsOrdinal (num n : M) := IsOrdinal.nat (num_mem_ω n)

lemma num_inj : ∀ {m n : ℕ}, (num m : M) = num n → m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => absurd h.symm (succ_ne_zero _)
  | _ + 1, 0, h => absurd h (succ_ne_zero _)
  | _ + 1, _ + 1, h => congrArg _ (num_inj (succ_inj.1 h))

lemma num_kelem (n : ℕ) : KElem K (num n : M) := by
  induction n with
  | zero => exact .empty
  | succ n ih => exact KElem.fun₁ (F := succ) ih

attribute [aesop 5 (rule_sets := [KDefinability]) safe] num_kelem

/-! ### The enumeration -/
/-- The twelve operations used by the enumeration: the nine operations of `IsOp`, the levels of the
cumulative hierarchy, the ordinals, and the parameter. -/
noncomputable def enumOp (n : ℕ) (x y a p : M) : M := match n with
  | 0 => x | 1 => doubleton x y | 2 => ⋃ˢ x | 3 => x \ y | 4 => x ×ˢ y | 5 => domain x
  | 6 => sndOp x y | 7 => liftOp x y | 8 => memOp x y | 9 => cum a | 10 => a | _ => p

lemma enumOp_kdefinable (n : ℕ) : KFun₄ K (enumOp n : M → M → M → M → M) := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _ + 11 => unfold enumOp; kdefinability

/-- `z` is the next value of the enumeration if `f` is the enumeration up to `ξ = dom f`. -/
def EnumStep (p f z : M) : Prop := ∃ i : Fin 12, ∃ a b, IsOrdinal a ∧ IsOrdinal b ∧
  domain f = opair (num i) (opair (succ a) (succ b)) ∧ z = enumOp i (f ‘ a) (f ‘ b) a p

omit [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
lemma KDef.fintype_exs {n : ℕ} {P : Fin n → (Fin k → M) → Prop} (h : ∀ i, KDef K (P i)) :
    KDef K fun v => ∃ i, P i v :=
  (KDef.not (KDef.fintype_all fun i => (h i).not)).of_iff fun v => by simp

instance EnumStep.kdefinable : KDef₃ K (EnumStep : M → M → M → Prop) :=
  KDef.fintype_exs fun i => by
    have := enumOp_kdefinable (K := K) (M := M) i
    kdefinability

noncomputable def enumMap (p f : M) : M := the (EnumStep p f)

instance enumMap.kdefinable : KFun₂ K (enumMap : M → M → M) :=
  KFun.the (P := fun v z => EnumStep (v 0) (v 1) z) (by kdefinability)

/-- **The enumeration of the sets definable from `p` and ordinals.** -/
noncomputable def enum (p ξ : M) : M := trec enumMap p ξ

instance enum.kdefinable : KFun₂ K (enum : M → M → M) := trec_kdefinable enumMap.kdefinable

instance enum.definable : ℒₛₑₜ-function₂[M] enum :=
  KDef.definable (enum.kdefinable (K := (∅ : Set M)))

/-- The index of the value of the `i`th operation. -/
noncomputable def idx (i : ℕ) (a b : M) : M := opair (num i) (opair (succ a) (succ b))

lemma idx_ordinal {i : ℕ} {a b : M} (ha : IsOrdinal a) (hb : IsOrdinal b) : IsOrdinal (idx i a b) :=
  opair_ordinal (num_ordinal i) (opair_ordinal ha.succ hb.succ)

theorem enum_idx (p : M) (i : Fin 12) {a b : M} (ha : IsOrdinal a) (hb : IsOrdinal b) :
    enum p (idx i a b) = enumOp i (enum p a) (enum p b) a p := by
  have h₁ := opair_ordinal ha.succ hb.succ
  obtain ⟨f, -, hdom, hval, h⟩ := trec_spec (F := enumMap) (p := p)
    (KFun₂.definable₁ (enumMap.kdefinable (K := (∅ : Set M))) p) (idx_ordinal (i := i) ha hb)
  have hs := subset_opair_right (num_ordinal (M := M) i) h₁
  have haξ : a ∈ idx i a b := hs _ (subset_opair_left ha.succ hb.succ _ (mem_succ_self a))
  have hbξ : b ∈ idx i a b := hs _ (subset_opair_right ha.succ hb.succ _ (mem_succ_self b))
  rw [enum, h, enum, enum, ← hval a haξ, ← hval b hbξ]
  refine the_eq ⟨i, a, b, ha, hb, hdom, rfl⟩ ?_
  rintro z ⟨i', a', b', ha', hb', hd, rfl⟩
  obtain ⟨h₂, h₃⟩ := opair_inj (num_ordinal _) h₁ (num_ordinal _)
    (opair_ordinal ha'.succ hb'.succ) (hdom.symm.trans hd)
  obtain ⟨h₄, h₅⟩ := opair_inj ha.succ hb.succ ha'.succ hb'.succ h₃
  obtain rfl := succ_inj.1 h₄
  obtain rfl := succ_inj.1 h₅
  rw [num_inj h₂]

/-! ### Ordinal definability -/
/-- `OD p`: the sets definable from `p` and ordinals. -/
def OD (p : M) : Set M := {x | ∃ ξ, IsOrdinal ξ ∧ x = enum p ξ}

instance OD.kdefinable : KDef₂ K (fun p x : M => x ∈ OD p) := by
  change KDef₂ K fun p x : M => ∃ ξ, IsOrdinal ξ ∧ x = enum p ξ
  kdefinability

lemma enumOp_congr {x y a b p : M} : ∀ i : ℕ, i < 9 → enumOp i x y a p = enumOp i x y b p
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl

lemma enumOp_mem_OD {p x y a z : M} (i : Fin 12) (hi : i.val < 9) (hx : x ∈ OD p) (hy : y ∈ OD p)
    (hz : z = enumOp i x y a p) : z ∈ OD p := by
  obtain ⟨ξ, hξ, rfl⟩ := hx
  obtain ⟨η, hη, rfl⟩ := hy
  exact ⟨_, idx_ordinal (i := i) hξ hη, by rw [enum_idx p i hξ hη, hz]; exact enumOp_congr _ hi⟩

lemma cum_mem_OD (p : M) {α : M} (hα : IsOrdinal α) : cum α ∈ OD p :=
  ⟨_, idx_ordinal hα hα, (enum_idx p 9 hα hα).symm⟩
lemma ordinal_mem_OD (p : M) {α : M} (hα : IsOrdinal α) : α ∈ OD p :=
  ⟨_, idx_ordinal hα hα, (enum_idx p 10 hα hα).symm⟩
lemma self_mem_OD (p : M) : p ∈ OD p :=
  ⟨_, idx_ordinal .empty .empty, (enum_idx p 11 .empty .empty).symm⟩

/-- `OD p` contains every set that is definable in `M` from parameters in `OD p`. -/
theorem OD.isDefClosed (p : M) : IsDefClosed (OD p) where
  op {x y z} hx hy h := by
    have key : ∀ i : Fin 12, i.val < 9 → z = enumOp i x y ∅ p → z ∈ OD p :=
      fun i hi hz => enumOp_mem_OD i hi hx hy hz
    rcases h with h | h | h | h | h | h | h | h | h
    exacts [key 0 (by decide) h, key 1 (by decide) h, key 2 (by decide) h, key 3 (by decide) h,
      key 4 (by decide) h, key 5 (by decide) h, key 6 (by decide) h, key 7 (by decide) h,
      key 8 (by decide) h]
  cof Y := by
    obtain ⟨α, hα, hY⟩ := exists_mem_cum Y
    exact ⟨_, cum_mem_OD p hα, fun x hx => cum_transitive hα hY hx⟩

theorem OD.subset_of_mem {p q : M} (h : p ∈ OD q) : OD p ⊆ OD q := by
  rintro _ ⟨ξ, hξ, rfl⟩
  exact (OD.isDefClosed q).fun_mem (f := fun v => enum (v 0) (v 1)) (v := ![p, ξ])
    enum.kdefinable (by simp [Fin.forall_fin_succ, h, ordinal_mem_OD q hξ])

/-- `OD p` is the least class that contains `p` and the ordinals and is closed under definability.
-/
theorem OD.least {p : M} (hK : IsDefClosed K) (hp : p ∈ K) (ho : ∀ α, IsOrdinal α → α ∈ K) :
    OD p ⊆ K := by
  rintro _ ⟨ξ, hξ, rfl⟩
  exact hK.fun_mem (f := fun v => enum (v 0) (v 1)) (v := ![p, ξ]) enum.kdefinable
    (by simp [Fin.forall_fin_succ, hp, ho ξ hξ])

/-- The sets definable from `q`, ordinals and a real. -/
def RealOD (q : M) : Set M := {x | ∃ r ∈ (ω : M) ^ (ω : M), x ∈ OD ⟨q, r⟩ₖ}

lemma of_kpair_OD {q r p : M} (h : (⟨q, r⟩ₖ : M) ∈ OD p) : q ∈ OD p ∧ r ∈ OD p := by
  have h₁ := (OD.isDefClosed p).fun_mem (f := fun v => kpair.π₁ (v 0)) (v := ![⟨q, r⟩ₖ])
    (by kdefinability) (by simpa using h)
  have h₂ := (OD.isDefClosed p).fun_mem (f := fun v => kpair.π₂ (v 0)) (v := ![⟨q, r⟩ₖ])
    (by kdefinability) (by simpa using h)
  exact ⟨by simpa using h₁, by simpa using h₂⟩

theorem RealOD.isDefClosed {q j : M} (hj : IsCoding j) (hjq : j ∈ OD q) : IsDefClosed (RealOD q)
    where
  op {x y z} hx hy h := by
    obtain ⟨r, hr, hx⟩ := hx
    obtain ⟨s, hs, hy⟩ := hy
    obtain ⟨t, ht, h0, h1, -⟩ := exists_code₃ hj hr hs hs
    have hK := OD.isDefClosed (⟨q, t⟩ₖ : M)
    obtain ⟨hq, ht'⟩ := of_kpair_OD (self_mem_OD (⟨q, t⟩ₖ : M))
    have hj' := OD.subset_of_mem hq hjq
    have hnth : ∀ n, IsOrdinal n → nth j t n ∈ OD (⟨q, t⟩ₖ : M) := fun n hn =>
      hK.fun_mem (f := fun v => nth (v 0) (v 1) (v 2)) (v := ![j, t, n]) (by kdefinability)
        (by simp [Fin.forall_fin_succ, hj', ht', ordinal_mem_OD _ hn])
    have hr' := h0 ▸ hnth 0 .empty
    have hs' := h1 ▸ hnth 1 (IsOrdinal.nat one_mem_ω)
    exact ⟨t, ht, hK.op (OD.subset_of_mem (hK.kpair_mem hq hr') hx)
      (OD.subset_of_mem (hK.kpair_mem hq hs') hy) h⟩
  cof Y := by
    obtain ⟨Z, hZ, hY⟩ := (OD.isDefClosed (⟨q, identity ω⟩ₖ : M)).cof Y
    exact ⟨Z, ⟨_, identity_mem_function ω, hZ⟩, hY⟩

end ADPlus
