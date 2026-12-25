import ADPlus.Language

/-!
# Set-theoretic notions inside a structure

`M` is any structure with one binary relation `ε`. Every quantifier below ranges over elements
of `M`, so "set", "function", "real" and "strategy" always mean an object of `M`. In particular
Lean's own choice principle does not provide any of these objects.
-/

open FirstOrder Language

universe u

namespace ADPlus

variable {M : Type u} [setLang.Structure M]

/-! ### Basic notions -/

/-- `a ⊆ b` -/
def Sub (a b : M) : Prop := ∀ x, x ε a → x ε b

/-- `e = ∅` -/
def IsEmp (e : M) : Prop := ∀ x, ¬ x ε e

/-- `s = n ∪ {n}` -/
def IsSucc (s n : M) : Prop := ∀ x, x ε s ↔ x ε n ∨ x = n

/-- `u = {a, b}` -/
def IsUPair (u a b : M) : Prop := ∀ x, x ε u ↔ x = a ∨ x = b

/-- `p = ⟨a, b⟩ = {{a}, {a, b}}` -/
def IsOPair (p a b : M) : Prop := ∃ s t, IsUPair s a a ∧ IsUPair t a b ∧ IsUPair p s t

/-- `⟨x, y⟩ ∈ f`. For a function `f` this says `f(x) = y`. -/
def App (f x y : M) : Prop := ∃ p, IsOPair p x y ∧ p ε f

/-- `f` is a function from `X` to `Y`, as a set of ordered pairs. -/
def IsFunc (f X Y : M) : Prop :=
  (∀ p, p ε f → ∃ x y, x ε X ∧ y ε Y ∧ IsOPair p x y) ∧ ∀ x, x ε X → ∃! y, App f x y

/-- `f` is a surjection from `X` onto `Y`. -/
def IsSurj (f X Y : M) : Prop := IsFunc f X Y ∧ ∀ y, y ε Y → ∃ x, x ε X ∧ App f x y

/-! ### Natural numbers, ordinals and reals -/

/-- `w` contains `∅` and is closed under successor. -/
def IsInductive (w : M) : Prop :=
  (∃ e, IsEmp e ∧ e ε w) ∧ ∀ n, n ε w → ∃ s, IsSucc s n ∧ s ε w

/-- `w = ω`, the least inductive set of `M`. It may be nonstandard. -/
def IsOmega (w : M) : Prop := IsInductive w ∧ ∀ v, IsInductive v → Sub w v

/-- `a` is a transitive set. -/
def IsTrans (a : M) : Prop := ∀ x, x ε a → Sub x a

/-- `a` is an ordinal: a transitive set of transitive sets. -/
def IsOrd (a : M) : Prop := IsTrans a ∧ ∀ x, x ε a → IsTrans x

/-- `κ` is an infinite cardinal: an ordinal containing `ω` that is not a surjective image of
any smaller ordinal. -/
def IsInfCard (κ : M) : Prop :=
  IsOrd κ ∧ (∃ w, IsOmega w ∧ Sub w κ) ∧ ∀ β, β ε κ → ¬ ∃ g, IsSurj g β κ

/-- `R = ω^ω`, the set of reals. -/
def IsReals (R : M) : Prop := ∃ w, IsOmega w ∧ ∀ x, x ε R ↔ IsFunc x w w

/-! ### Games -/

/-- `p ∈ X^ω` -/
def IsPlay (p X : M) : Prop := ∃ w, IsOmega w ∧ IsFunc p w X

/-- `s = p ↾ n` -/
def IsRestr (s p n : M) : Prop := ∀ q, q ε s ↔ q ε p ∧ ∃ k y, k ε n ∧ IsOPair q k y

/-- `n` is an even natural number: some set contains `0` and `n`, and contains exactly one of
`k`, `k + 1` for each `k < n`. -/
def IsEvenNat (n : M) : Prop := ∃ w e z, IsOmega w ∧ n ε w ∧ IsEmp z ∧ z ε e ∧ n ε e ∧
  ∀ k s, k ε n → IsSucc s k → (s ε e ↔ ¬ k ε e)

/-- `σ` is a function from `X^{<ω}` to `X`. -/
def IsStrategy (σ X : M) : Prop := ∃ S w, IsOmega w ∧
  (∀ s, s ε S ↔ ∃ n, n ε w ∧ IsFunc s n X) ∧ IsFunc σ S X

/-- `p(n) = σ(p ↾ n)` -/
def FollowsAt (σ p n : M) : Prop := ∃ s y, IsRestr s p n ∧ App σ s y ∧ App p n y

/-- Player I, who moves at even stages, follows `σ` in the play `p`. -/
def FollowsI (σ p : M) : Prop := ∀ w n, IsOmega w → n ε w → IsEvenNat n → FollowsAt σ p n

/-- Player II, who moves at odd stages, follows `σ` in the play `p`. -/
def FollowsII (σ p : M) : Prop := ∀ w n, IsOmega w → n ε w → ¬ IsEvenNat n → FollowsAt σ p n

/-- The length-`ω` game with moves in `X`, won by I exactly when the play is in `A`, is
determined. -/
def Determined (X A : M) : Prop :=
  (∃ σ, IsStrategy σ X ∧ ∀ p, IsPlay p X → FollowsI σ p → p ε A) ∨
  (∃ σ, IsStrategy σ X ∧ ∀ p, IsPlay p X → FollowsII σ p → ¬ p ε A)

/-! ### Sets of reals -/

/-- `B = {x ∈ R : x(n) = m}` for some natural numbers `n` and `m`. -/
def IsBasic (R B : M) : Prop :=
  ∃ w n m, IsOmega w ∧ n ε w ∧ m ε w ∧ ∀ x, x ε B ↔ x ε R ∧ App x n m

/-! #### Infinitary Borel codes

A code is an ordered pair `⟨T, ℓ⟩`. Here `T` is a wellfounded tree of finite sequences of ordinals
and `ℓ` labels each node as a basic test, a complement or a union. The label of a basic test
`x(n) = m` is `⟨n, m⟩`, the label of a complement is `0 = ∅`, and the label of a union is
`1 = {∅}`; these are pairwise distinct. A code is evaluated at one real at a time, so that it can be
moved to an inner model and evaluated there. -/

/-- `s` is a function with domain `n`. -/
def HasDom (s n : M) : Prop := ∃ Y, IsFunc s n Y

/-- `T` is a nonempty set of finite sequences of ordinals, closed under initial segments. -/
def IsOrdTree (T : M) : Prop :=
  (∃ γ w, IsOrd γ ∧ IsOmega w ∧ ∀ s, s ε T → ∃ n, n ε w ∧ IsFunc s n γ) ∧
  (∃ s, s ε T) ∧
  ∀ s n k r, s ε T → HasDom s n → k ε n → IsRestr r s k → r ε T

/-- Every nonempty subset of `T` has a member with no proper extension in that subset. -/
def IsWFTree (T : M) : Prop :=
  ∀ D, Sub D T → (∃ s, s ε D) → ∃ s, s ε D ∧ ∀ t, t ε D → Sub s t → t = s

/-- `t` is an immediate successor of `s` in `T`: it lies in `T` and is one entry longer. -/
def IsChild (T s t : M) : Prop :=
  t ε T ∧ ∃ n n', HasDom s n ∧ IsSucc n' n ∧ HasDom t n' ∧ IsRestr s t n

/-- `l = ⟨n, m⟩` for natural numbers `n` and `m`: the test `x(n) = m`. -/
def IsBasicLabel (l n m : M) : Prop := ∃ w, IsOmega w ∧ n ε w ∧ m ε w ∧ IsOPair l n m

/-- `l = ∅`, the label of a complement. -/
def IsNegLabel (l : M) : Prop := IsEmp l

/-- `l = {∅}`, the label of a union. -/
def IsUnionLabel (l : M) : Prop := ∃ z, IsEmp z ∧ IsSucc l z

/-- `⟨T, ℓ⟩` is a wellfounded Boolean tree: basic tests occur only at leaves, a complement node
has exactly one immediate successor, and a union node may have any number of them. The successors
are wellordered by their last entries, which are ordinals. -/
def IsBoolTree (T l : M) : Prop :=
  IsOrdTree T ∧ IsWFTree T ∧ (∃ Y, IsFunc l T Y) ∧
  ∀ s a, s ε T → App l s a →
    ((∃ n m, IsBasicLabel a n m) ∧ ∀ t, ¬ IsChild T s t) ∨
    (IsNegLabel a ∧ ∃ t, IsChild T s t ∧ ∀ t', IsChild T s t' → t' = t) ∨
    IsUnionLabel a

/-- `E` is the set of nodes of the tree `⟨T, ℓ⟩` that are true at the real `x`. -/
def IsTruthSet (T l x E : M) : Prop :=
  Sub E T ∧ ∀ s a, s ε T → App l s a →
    (∀ n m, IsBasicLabel a n m → (s ε E ↔ App x n m)) ∧
    (IsNegLabel a → (s ε E ↔ ∃ t, IsChild T s t ∧ ¬ t ε E)) ∧
    (IsUnionLabel a → (s ε E ↔ ∃ t, IsChild T s t ∧ t ε E))

/-- `c` is an `∞`-Borel code. -/
def IsBorelCode (c : M) : Prop := ∃ T l, IsOPair c T l ∧ IsBoolTree T l

/-- The code `c` is true at the real `x`: the root, which is the empty sequence, is true. -/
def CodeTrue (c x : M) : Prop :=
  ∃ T l E z, IsOPair c T l ∧ IsTruthSet T l x E ∧ IsEmp z ∧ z ε E

/-- `A` is `∞`-Borel: some code is true at exactly the reals in `A`. -/
def IsInfBorel (R A : M) : Prop :=
  ∃ c, IsBorelCode c ∧ ∀ x, x ε A ↔ x ε R ∧ CodeTrue c x

/-- Alternative form of `IsInfBorel`, **not used in the main statement**. `A` is a term of an
ordinal-indexed sequence `f` of subsets of `R`, each of which is basic, or the complement of an
earlier term, or the union of a set of earlier terms. Its equivalence with `IsInfBorel` in ZF is
not proved in this project. -/
def IsInfBorelSeq (R A : M) : Prop :=
  ∃ δ f P, IsOrd δ ∧ (∀ B, B ε P ↔ Sub B R) ∧ IsFunc f δ P ∧ (∃ α, App f α A) ∧
    ∀ α B, App f α B →
      IsBasic R B ∨
      (∃ β C, β ε α ∧ App f β C ∧ ∀ x, x ε B ↔ x ε R ∧ ¬ x ε C) ∨
      (∃ s, Sub s α ∧ ∀ x, x ε B ↔ ∃ β C, β ε s ∧ App f β C ∧ x ε C)

/-- `A` is `κ`-Suslin: for some set `T`,
`A = {x ∈ R : ∃ f ∈ κ^ω, ∀ n, ⟨x ↾ n, f ↾ n⟩ ∈ T}`. -/
def IsSuslinAt (R A κ : M) : Prop :=
  ∃ w T, IsOmega w ∧ ∀ x, x ε A ↔ x ε R ∧
    ∃ f, IsFunc f w κ ∧ ∀ n, n ε w →
      ∃ s t q, IsRestr s x n ∧ IsRestr t f n ∧ IsOPair q s t ∧ q ε T

/-- `A` is Suslin: it is `κ`-Suslin for some infinite cardinal `κ`. -/
def IsSuslin (R A : M) : Prop := ∃ κ, IsInfCard κ ∧ IsSuslinAt R A κ

/-- `A` is `κ`-Suslin for some infinite cardinal `κ < Θ`, that is, for some infinite cardinal
that is a surjective image of `R`. -/
def IsSuslinBelowTheta (R A : M) : Prop :=
  ∃ κ, IsInfCard κ ∧ (∃ g, IsSurj g R κ) ∧ IsSuslinAt R A κ

/-- `h`, defined on a set `S` of `ω`-sequences and with real values, is continuous: each digit of
`h(p)` depends only on a finite initial segment of `p`. -/
def IsCont (h S : M) : Prop :=
  ∀ w p n, IsOmega w → p ε S → n ε w → ∃ k, k ε w ∧ ∀ q, q ε S →
    (∀ i y, i ε k → (App p i y ↔ App q i y)) →
    ∀ x x' m, App h p x → App h q x' → (App x n m ↔ App x' n m)

end ADPlus
