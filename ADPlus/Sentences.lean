import ADPlus.Statement

/-!
# The main statement as a first-order sentence

Each notion of `ADPlus.Internal` is written here as an actual formula of set theory, and a
`realize_…` lemma proves that the formula means the readable definition in every structure. This
certifies that `AD_ℝ`, `AD⁺` and the Suslin property are first-order, and lets the main statement be
expressed as semantic entailment `ZF ∪ {AD_ℝ} ⊨ᵇ …`.
-/

open FirstOrder Language

universe u

namespace ADPlus

/-- Universal quantification, naming the new variable. -/
def fAll {n : ℕ} (f : Fin (n + 1) → Fml (n + 1)) : Fml n := (f (Fin.last n)).all
/-- Existential quantification, naming the new variable. -/
def fEx {n : ℕ} (f : Fin (n + 1) → Fml (n + 1)) : Fml n := (f (Fin.last n)).ex

variable {M : Type u} [setLang.Structure M] {n : ℕ} (v : Empty → M) (xs : Fin n → M)

@[simp] lemma realize_fAll (f : Fin (n + 1) → Fml (n + 1)) :
    (fAll f).Realize v xs ↔ ∀ x : M, (f (Fin.last n)).Realize v (Fin.snoc xs x) := by
  simp [fAll]
@[simp] lemma realize_fEx (f : Fin (n + 1) → Fml (n + 1)) :
    (fEx f).Realize v xs ↔ ∃ x : M, (f (Fin.last n)).Realize v (Fin.snoc xs x) := by
  simp [fEx]

/-- The formula expressing `Sub`. -/
def fSub {n : ℕ} (a b : Fin n) : Fml n :=
  fAll fun x => fMem x a⁺ ⟹ fMem x b⁺
@[simp] lemma realize_fSub (a b : Fin n) :
    (fSub a b).Realize v xs ↔ Sub (xs a) (xs b) := by
  simp [fSub, Sub]

/-- The formula expressing `IsEmp`. -/
def fIsEmp {n : ℕ} (e : Fin n) : Fml n :=
  fAll fun x => ∼(fMem x e⁺)
@[simp] lemma realize_fIsEmp (e : Fin n) :
    (fIsEmp e).Realize v xs ↔ IsEmp (xs e) := by
  simp [fIsEmp, IsEmp]

/-- The formula expressing `IsSucc`. -/
def fIsSucc {n : ℕ} (s k : Fin n) : Fml n :=
  fAll fun x => fMem x s⁺ ⇔ (fMem x k⁺ ⊔ fEq x k⁺)
@[simp] lemma realize_fIsSucc (s k : Fin n) :
    (fIsSucc s k).Realize v xs ↔ IsSucc (xs s) (xs k) := by
  simp [fIsSucc, IsSucc]

/-- The formula expressing `IsUPair`. -/
def fIsUPair {n : ℕ} (c a b : Fin n) : Fml n :=
  fAll fun x => fMem x c⁺ ⇔ (fEq x a⁺ ⊔ fEq x b⁺)
@[simp] lemma realize_fIsUPair (c a b : Fin n) :
    (fIsUPair c a b).Realize v xs ↔ IsUPair (xs c) (xs a) (xs b) := by
  simp [fIsUPair, IsUPair]

/-- The formula expressing `IsOPair`. -/
def fIsOPair {n : ℕ} (p a b : Fin n) : Fml n :=
  fEx fun s => fEx fun t => fIsUPair s⁺ a⁺⁺ a⁺⁺ ⊓ (fIsUPair t a⁺⁺ b⁺⁺ ⊓ fIsUPair p⁺⁺ s⁺ t)
@[simp] lemma realize_fIsOPair (p a b : Fin n) :
    (fIsOPair p a b).Realize v xs ↔ IsOPair (xs p) (xs a) (xs b) := by
  simp [fIsOPair, IsOPair]

/-- The formula expressing `App`. -/
def fApp {n : ℕ} (f x y : Fin n) : Fml n :=
  fEx fun p => fIsOPair p x⁺ y⁺ ⊓ fMem p f⁺
@[simp] lemma realize_fApp (f x y : Fin n) :
    (fApp f x y).Realize v xs ↔ App (xs f) (xs x) (xs y) := by
  simp [fApp, App]

/-- The formula expressing `IsFunc`. -/
def fIsFunc {n : ℕ} (f X Y : Fin n) : Fml n :=
  (fAll fun p => fMem p f⁺ ⟹ fEx fun x => fEx fun y =>
    fMem x⁺ X⁺⁺⁺ ⊓ (fMem y Y⁺⁺⁺ ⊓ fIsOPair p⁺⁺ x⁺ y)) ⊓
  fAll fun x => fMem x X⁺ ⟹ fEx fun y => fApp f⁺⁺ x⁺ y ⊓ (fAll fun z => fApp f⁺⁺⁺ x⁺⁺ z ⟹ fEq z y⁺)
@[simp] lemma realize_fIsFunc (f X Y : Fin n) :
    (fIsFunc f X Y).Realize v xs ↔ IsFunc (xs f) (xs X) (xs Y) := by
  simp [fIsFunc, IsFunc, ExistsUnique]

/-- The formula expressing `IsSurj`. -/
def fIsSurj {n : ℕ} (f X Y : Fin n) : Fml n :=
  fIsFunc f X Y ⊓ fAll fun y => fMem y Y⁺ ⟹ fEx fun x => fMem x X⁺⁺ ⊓ fApp f⁺⁺ x y⁺
@[simp] lemma realize_fIsSurj (f X Y : Fin n) :
    (fIsSurj f X Y).Realize v xs ↔ IsSurj (xs f) (xs X) (xs Y) := by
  simp [fIsSurj, IsSurj]

/-- The formula expressing `IsInductive`. -/
def fIsInductive {n : ℕ} (w : Fin n) : Fml n :=
  (fEx fun e => fIsEmp e ⊓ fMem e w⁺) ⊓
  fAll fun k => fMem k w⁺ ⟹ fEx fun s => fIsSucc s k⁺ ⊓ fMem s w⁺⁺
@[simp] lemma realize_fIsInductive (w : Fin n) :
    (fIsInductive w).Realize v xs ↔ IsInductive (xs w) := by
  simp [fIsInductive, IsInductive]

/-- The formula expressing `IsOmega`. -/
def fIsOmega {n : ℕ} (w : Fin n) : Fml n :=
  fIsInductive w ⊓ fAll fun z => fIsInductive z ⟹ fSub w⁺ z
@[simp] lemma realize_fIsOmega (w : Fin n) :
    (fIsOmega w).Realize v xs ↔ IsOmega (xs w) := by
  simp [fIsOmega, IsOmega]

/-- The formula expressing `IsTrans`. -/
def fIsTrans {n : ℕ} (a : Fin n) : Fml n :=
  fAll fun x => fMem x a⁺ ⟹ fSub x a⁺
@[simp] lemma realize_fIsTrans (a : Fin n) :
    (fIsTrans a).Realize v xs ↔ IsTrans (xs a) := by
  simp [fIsTrans, IsTrans]

/-- The formula expressing `IsOrd`. -/
def fIsOrd {n : ℕ} (a : Fin n) : Fml n :=
  fIsTrans a ⊓ fAll fun x => fMem x a⁺ ⟹ fIsTrans x
@[simp] lemma realize_fIsOrd (a : Fin n) :
    (fIsOrd a).Realize v xs ↔ IsOrd (xs a) := by
  simp [fIsOrd, IsOrd]

/-- The formula expressing `IsInfCard`. -/
def fIsInfCard {n : ℕ} (κ : Fin n) : Fml n :=
  fIsOrd κ ⊓ ((fEx fun w => fIsOmega w ⊓ fSub w κ⁺) ⊓
  fAll fun β => fMem β κ⁺ ⟹ ∼(fEx fun g => fIsSurj g β⁺ κ⁺⁺))
@[simp] lemma realize_fIsInfCard (κ : Fin n) :
    (fIsInfCard κ).Realize v xs ↔ IsInfCard (xs κ) := by
  simp [fIsInfCard, IsInfCard]

/-- The formula expressing `IsReals`. -/
def fIsReals {n : ℕ} (R : Fin n) : Fml n :=
  fEx fun w => fIsOmega w ⊓ fAll fun x => fMem x R⁺⁺ ⇔ fIsFunc x w⁺ w⁺
@[simp] lemma realize_fIsReals (R : Fin n) :
    (fIsReals R).Realize v xs ↔ IsReals (xs R) := by
  simp [fIsReals, IsReals]

/-- The formula expressing `IsPlay`. -/
def fIsPlay {n : ℕ} (p X : Fin n) : Fml n :=
  fEx fun w => fIsOmega w ⊓ fIsFunc p⁺ w X⁺
@[simp] lemma realize_fIsPlay (p X : Fin n) :
    (fIsPlay p X).Realize v xs ↔ IsPlay (xs p) (xs X) := by
  simp [fIsPlay, IsPlay]

/-- The formula expressing `IsRestr`. -/
def fIsRestr {n : ℕ} (s p k : Fin n) : Fml n :=
  fAll fun q => fMem q s⁺ ⇔ (fMem q p⁺ ⊓
  fEx fun i => fEx fun y => fMem i⁺ k⁺⁺⁺ ⊓ fIsOPair q⁺⁺ i⁺ y)
@[simp] lemma realize_fIsRestr (s p k : Fin n) :
    (fIsRestr s p k).Realize v xs ↔ IsRestr (xs s) (xs p) (xs k) := by
  simp [fIsRestr, IsRestr]

/-- The formula expressing `IsEvenNat`. -/
def fIsEvenNat {n : ℕ} (k : Fin n) : Fml n :=
  fEx fun w => fEx fun e => fEx fun z => fIsOmega w⁺⁺ ⊓ (fMem k⁺⁺⁺ w⁺⁺ ⊓ (fIsEmp z ⊓
  (fMem z e⁺ ⊓ (fMem k⁺⁺⁺ e⁺ ⊓ fAll fun i => fAll fun s =>
    fMem i⁺ k⁺⁺⁺⁺⁺ ⟹ (fIsSucc s i⁺ ⟹ (fMem s e⁺⁺⁺ ⇔ ∼(fMem i⁺ e⁺⁺⁺)))))))
@[simp] lemma realize_fIsEvenNat (k : Fin n) :
    (fIsEvenNat k).Realize v xs ↔ IsEvenNat (xs k) := by
  simp [fIsEvenNat, IsEvenNat]

/-- The formula expressing `IsStrategy`. -/
def fIsStrategy {n : ℕ} (σ X : Fin n) : Fml n :=
  fEx fun S => fEx fun w => fIsOmega w ⊓ ((fAll fun s => fMem s S⁺⁺ ⇔
  fEx fun k => fMem k w⁺⁺ ⊓ fIsFunc s⁺ k X⁺⁺⁺⁺) ⊓ fIsFunc σ⁺⁺ S⁺ X⁺⁺)
@[simp] lemma realize_fIsStrategy (σ X : Fin n) :
    (fIsStrategy σ X).Realize v xs ↔ IsStrategy (xs σ) (xs X) := by
  simp [fIsStrategy, IsStrategy]

/-- The formula expressing `FollowsAt`. -/
def fFollowsAt {n : ℕ} (σ p k : Fin n) : Fml n :=
  fEx fun s => fEx fun y =>
  fIsRestr s⁺ p⁺⁺ k⁺⁺ ⊓ (fApp σ⁺⁺ s⁺ y ⊓ fApp p⁺⁺ k⁺⁺ y)
@[simp] lemma realize_fFollowsAt (σ p k : Fin n) :
    (fFollowsAt σ p k).Realize v xs ↔ FollowsAt (xs σ) (xs p) (xs k) := by
  simp [fFollowsAt, FollowsAt]

/-- The formula expressing `FollowsI`. -/
def fFollowsI {n : ℕ} (σ p : Fin n) : Fml n :=
  fAll fun w => fAll fun k =>
  fIsOmega w⁺ ⟹ (fMem k w⁺ ⟹ (fIsEvenNat k ⟹ fFollowsAt σ⁺⁺ p⁺⁺ k))
@[simp] lemma realize_fFollowsI (σ p : Fin n) :
    (fFollowsI σ p).Realize v xs ↔ FollowsI (xs σ) (xs p) := by
  simp [fFollowsI, FollowsI]

/-- The formula expressing `FollowsII`. -/
def fFollowsII {n : ℕ} (σ p : Fin n) : Fml n :=
  fAll fun w => fAll fun k =>
  fIsOmega w⁺ ⟹ (fMem k w⁺ ⟹ (∼(fIsEvenNat k) ⟹ fFollowsAt σ⁺⁺ p⁺⁺ k))
@[simp] lemma realize_fFollowsII (σ p : Fin n) :
    (fFollowsII σ p).Realize v xs ↔ FollowsII (xs σ) (xs p) := by
  simp [fFollowsII, FollowsII]

/-- The formula expressing `Determined`. -/
def fDetermined {n : ℕ} (X A : Fin n) : Fml n :=
  (fEx fun σ => fIsStrategy σ X⁺ ⊓
    fAll fun p => fIsPlay p X⁺⁺ ⟹ (fFollowsI σ⁺ p ⟹ fMem p A⁺⁺)) ⊔
  (fEx fun σ => fIsStrategy σ X⁺ ⊓
    fAll fun p => fIsPlay p X⁺⁺ ⟹ (fFollowsII σ⁺ p ⟹ ∼(fMem p A⁺⁺)))
@[simp] lemma realize_fDetermined (X A : Fin n) :
    (fDetermined X A).Realize v xs ↔ Determined (xs X) (xs A) := by
  simp [fDetermined, Determined]

/-- The formula expressing `HasDom`. -/
def fHasDom {n : ℕ} (s k : Fin n) : Fml n :=
  fEx fun Y => fIsFunc s⁺ k⁺ Y
@[simp] lemma realize_fHasDom (s k : Fin n) :
    (fHasDom s k).Realize v xs ↔ HasDom (xs s) (xs k) := by
  simp [fHasDom, HasDom]

/-- The formula expressing `IsOrdTree`. -/
def fIsOrdTree {n : ℕ} (T : Fin n) : Fml n :=
  (fEx fun γ => fEx fun w => fIsOrd γ⁺ ⊓ (fIsOmega w ⊓ fAll fun s => fMem s T⁺⁺⁺ ⟹
    fEx fun k => fMem k w⁺⁺ ⊓ fIsFunc s⁺ k γ⁺⁺⁺)) ⊓
  ((fEx fun s => fMem s T⁺) ⊓
  fAll fun s => fAll fun k => fAll fun i => fAll fun r => fMem s⁺⁺⁺ T⁺⁺⁺⁺ ⟹
    (fHasDom s⁺⁺⁺ k⁺⁺ ⟹ (fMem i⁺ k⁺⁺ ⟹ (fIsRestr r s⁺⁺⁺ i⁺ ⟹ fMem r T⁺⁺⁺⁺))))
@[simp] lemma realize_fIsOrdTree (T : Fin n) :
    (fIsOrdTree T).Realize v xs ↔ IsOrdTree (xs T) := by
  simp [fIsOrdTree, IsOrdTree]

/-- The formula expressing `IsWFTree`. -/
def fIsWFTree {n : ℕ} (T : Fin n) : Fml n :=
  fAll fun D => fSub D T⁺ ⟹ ((fEx fun s => fMem s D⁺) ⟹ fEx fun s =>
  fMem s D⁺ ⊓ fAll fun t => fMem t D⁺⁺ ⟹ (fSub s⁺ t ⟹ fEq t s⁺))
@[simp] lemma realize_fIsWFTree (T : Fin n) :
    (fIsWFTree T).Realize v xs ↔ IsWFTree (xs T) := by
  simp [fIsWFTree, IsWFTree]

/-- The formula expressing `IsChild`. -/
def fIsChild {n : ℕ} (T s t : Fin n) : Fml n :=
  fMem t T ⊓ fEx fun k => fEx fun k' =>
  fHasDom s⁺⁺ k⁺ ⊓ (fIsSucc k' k⁺ ⊓ (fHasDom t⁺⁺ k' ⊓ fIsRestr s⁺⁺ t⁺⁺ k⁺))
@[simp] lemma realize_fIsChild (T s t : Fin n) :
    (fIsChild T s t).Realize v xs ↔ IsChild (xs T) (xs s) (xs t) := by
  simp [fIsChild, IsChild]

/-- The formula expressing `IsBasicLabel`. -/
def fIsBasicLabel {n : ℕ} (l k m : Fin n) : Fml n :=
  fEx fun w => fIsOmega w ⊓ (fMem k⁺ w ⊓ (fMem m⁺ w ⊓ fIsOPair l⁺ k⁺ m⁺))
@[simp] lemma realize_fIsBasicLabel (l k m : Fin n) :
    (fIsBasicLabel l k m).Realize v xs ↔ IsBasicLabel (xs l) (xs k) (xs m) := by
  simp [fIsBasicLabel, IsBasicLabel]

/-- The formula expressing `IsNegLabel`. -/
def fIsNegLabel {n : ℕ} (l : Fin n) : Fml n :=
  fIsEmp l
@[simp] lemma realize_fIsNegLabel (l : Fin n) :
    (fIsNegLabel l).Realize v xs ↔ IsNegLabel (xs l) := by
  simp [fIsNegLabel, IsNegLabel]

/-- The formula expressing `IsUnionLabel`. -/
def fIsUnionLabel {n : ℕ} (l : Fin n) : Fml n :=
  fEx fun z => fIsEmp z ⊓ fIsSucc l⁺ z
@[simp] lemma realize_fIsUnionLabel (l : Fin n) :
    (fIsUnionLabel l).Realize v xs ↔ IsUnionLabel (xs l) := by
  simp [fIsUnionLabel, IsUnionLabel]

/-- The formula expressing `IsBoolTree`. -/
def fIsBoolTree {n : ℕ} (T l : Fin n) : Fml n :=
  fIsOrdTree T ⊓ (fIsWFTree T ⊓ ((fEx fun Y => fIsFunc l⁺ T⁺ Y) ⊓
  fAll fun s => fAll fun a => fMem s⁺ T⁺⁺ ⟹ (fApp l⁺⁺ s⁺ a ⟹
    (((fEx fun k => fEx fun m => fIsBasicLabel a⁺⁺ k⁺ m) ⊓
        fAll fun t => ∼(fIsChild T⁺⁺⁺ s⁺⁺ t)) ⊔
      ((fIsNegLabel a ⊓ fEx fun t => fIsChild T⁺⁺⁺ s⁺⁺ t ⊓
          fAll fun t' => fIsChild T⁺⁺⁺⁺ s⁺⁺⁺ t' ⟹ fEq t' t⁺) ⊔
        fIsUnionLabel a)))))
@[simp] lemma realize_fIsBoolTree (T l : Fin n) :
    (fIsBoolTree T l).Realize v xs ↔ IsBoolTree (xs T) (xs l) := by
  simp [fIsBoolTree, IsBoolTree]

/-- The formula expressing `IsTruthSet`. -/
def fIsTruthSet {n : ℕ} (T l x E : Fin n) : Fml n :=
  fSub E T ⊓ fAll fun s => fAll fun a => fMem s⁺ T⁺⁺ ⟹ (fApp l⁺⁺ s⁺ a ⟹
  ((fAll fun k => fAll fun m => fIsBasicLabel a⁺⁺ k⁺ m ⟹
      (fMem s⁺⁺⁺ E⁺⁺⁺⁺ ⇔ fApp x⁺⁺⁺⁺ k⁺ m)) ⊓
    ((fIsNegLabel a ⟹ (fMem s⁺ E⁺⁺ ⇔
        fEx fun t => fIsChild T⁺⁺⁺ s⁺⁺ t ⊓ ∼(fMem t E⁺⁺⁺))) ⊓
      (fIsUnionLabel a ⟹ (fMem s⁺ E⁺⁺ ⇔
        fEx fun t => fIsChild T⁺⁺⁺ s⁺⁺ t ⊓ fMem t E⁺⁺⁺)))))
@[simp] lemma realize_fIsTruthSet (T l x E : Fin n) :
    (fIsTruthSet T l x E).Realize v xs ↔ IsTruthSet (xs T) (xs l) (xs x) (xs E) := by
  simp [fIsTruthSet, IsTruthSet]

/-- The formula expressing `IsBorelCode`. -/
def fIsBorelCode {n : ℕ} (c : Fin n) : Fml n :=
  fEx fun T => fEx fun l => fIsOPair c⁺⁺ T⁺ l ⊓ fIsBoolTree T⁺ l
@[simp] lemma realize_fIsBorelCode (c : Fin n) :
    (fIsBorelCode c).Realize v xs ↔ IsBorelCode (xs c) := by
  simp [fIsBorelCode, IsBorelCode]

/-- The formula expressing `CodeTrue`. -/
def fCodeTrue {n : ℕ} (c x : Fin n) : Fml n :=
  fEx fun T => fEx fun l => fEx fun E => fEx fun z =>
  fIsOPair c⁺⁺⁺⁺ T⁺⁺⁺ l⁺⁺ ⊓ (fIsTruthSet T⁺⁺⁺ l⁺⁺ x⁺⁺⁺⁺ E⁺ ⊓ (fIsEmp z ⊓ fMem z E⁺))
@[simp] lemma realize_fCodeTrue (c x : Fin n) :
    (fCodeTrue c x).Realize v xs ↔ CodeTrue (xs c) (xs x) := by
  simp [fCodeTrue, CodeTrue]

/-- The formula expressing `IsInfBorel`. -/
def fIsInfBorel {n : ℕ} (R A : Fin n) : Fml n :=
  fEx fun c => fIsBorelCode c ⊓
  fAll fun x => fMem x A⁺⁺ ⇔ (fMem x R⁺⁺ ⊓ fCodeTrue c⁺ x)
@[simp] lemma realize_fIsInfBorel (R A : Fin n) :
    (fIsInfBorel R A).Realize v xs ↔ IsInfBorel (xs R) (xs A) := by
  simp [fIsInfBorel, IsInfBorel]

/-- The formula expressing `IsSuslinAt`. -/
def fIsSuslinAt {n : ℕ} (R A κ : Fin n) : Fml n :=
  fEx fun w => fEx fun T => fIsOmega w⁺ ⊓ fAll fun x => fMem x A⁺⁺⁺ ⇔ (fMem x R⁺⁺⁺ ⊓
  fEx fun f => fIsFunc f w⁺⁺⁺ κ⁺⁺⁺⁺ ⊓ fAll fun k => fMem k w⁺⁺⁺⁺ ⟹
    fEx fun s => fEx fun t => fEx fun q => fIsRestr s⁺⁺ x⁺⁺⁺⁺⁺ k⁺⁺⁺ ⊓
      (fIsRestr t⁺ f⁺⁺⁺⁺ k⁺⁺⁺ ⊓ (fIsOPair q s⁺⁺ t⁺ ⊓ fMem q T⁺⁺⁺⁺⁺⁺)))
@[simp] lemma realize_fIsSuslinAt (R A κ : Fin n) :
    (fIsSuslinAt R A κ).Realize v xs ↔ IsSuslinAt (xs R) (xs A) (xs κ) := by
  simp [fIsSuslinAt, IsSuslinAt]

/-- The formula expressing `IsSuslin`. -/
def fIsSuslin {n : ℕ} (R A : Fin n) : Fml n :=
  fEx fun κ => fIsInfCard κ ⊓ fIsSuslinAt R⁺ A⁺ κ
@[simp] lemma realize_fIsSuslin (R A : Fin n) :
    (fIsSuslin R A).Realize v xs ↔ IsSuslin (xs R) (xs A) := by
  simp [fIsSuslin, IsSuslin]

/-- The formula expressing `IsSuslinBelowTheta`. -/
def fIsSuslinBelowTheta {n : ℕ} (R A : Fin n) : Fml n :=
  fEx fun κ => fIsInfCard κ ⊓
  ((fEx fun g => fIsSurj g R⁺⁺ κ⁺) ⊓ fIsSuslinAt R⁺ A⁺ κ)
@[simp] lemma realize_fIsSuslinBelowTheta (R A : Fin n) :
    (fIsSuslinBelowTheta R A).Realize v xs ↔ IsSuslinBelowTheta (xs R) (xs A) := by
  simp [fIsSuslinBelowTheta, IsSuslinBelowTheta]

/-- The formula expressing `IsCont`. -/
def fIsCont {n : ℕ} (h S : Fin n) : Fml n :=
  fAll fun w => fAll fun p => fAll fun k => fIsOmega w⁺⁺ ⟹ (fMem p⁺ S⁺⁺⁺ ⟹ (fMem k w⁺⁺ ⟹
  fEx fun j => fMem j w⁺⁺⁺ ⊓ fAll fun q => fMem q S⁺⁺⁺⁺⁺ ⟹
    ((fAll fun i => fAll fun y => fMem i⁺ j⁺⁺⁺ ⟹ (fApp p⁺⁺⁺⁺⁺ i⁺ y ⇔ fApp q⁺⁺ i⁺ y)) ⟹
    fAll fun x => fAll fun x' => fAll fun m =>
      fApp h⁺⁺⁺⁺⁺⁺⁺⁺ p⁺⁺⁺⁺⁺⁺ x⁺⁺ ⟹ (fApp h⁺⁺⁺⁺⁺⁺⁺⁺ q⁺⁺⁺ x'⁺ ⟹
        (fApp x⁺⁺ k⁺⁺⁺⁺⁺ m ⇔ fApp x'⁺ k⁺⁺⁺⁺⁺ m)))))
@[simp] lemma realize_fIsCont (h S : Fin n) :
    (fIsCont h S).Realize v xs ↔ IsCont (xs h) (xs S) := by
  simp [fIsCont, IsCont]

/-! ### The sentences -/

/-- The formula behind `adRealSentence`, in any context. -/
def fAdReal {n : ℕ} : Fml n :=
  fAll fun R => fIsReals R ⟹ fAll fun A =>
    (fAll fun p => fMem p A⁺ ⟹ fIsPlay p R⁺⁺) ⟹ fDetermined R⁺ A
lemma realize_fAdReal : (fAdReal (n := n)).Realize v xs ↔
    ADReal M := by
  simp [-forall_exists_index, fAdReal, ADReal]

/-- `AD_ℝ`, as a first-order sentence. -/
def adRealSentence : setLang.Sentence := fAdReal
theorem realize_adRealSentence :
    M ⊨ adRealSentence ↔ ADReal M := realize_fAdReal _ _

/-- The formula behind `dcRealSentence`, in any context. -/
def fDcReal {n : ℕ} : Fml n :=
  fAll fun R => fAll fun X => fAll fun E =>
    fIsReals R⁺⁺ ⟹ (fSub X⁺ R⁺⁺ ⟹ ((fEx fun x => fMem x X⁺⁺) ⟹
    ((fAll fun x => fMem x X⁺⁺ ⟹ fEx fun y => fMem y X⁺⁺⁺ ⊓ fApp E⁺⁺ x⁺ y) ⟹
    fEx fun w => fEx fun f => fIsOmega w⁺ ⊓ (fIsFunc f w⁺ X⁺⁺⁺ ⊓
      fAll fun k => fAll fun s => fAll fun x => fAll fun y => fMem k⁺⁺⁺ w⁺⁺⁺⁺⁺ ⟹
        (fIsSucc s⁺⁺ k⁺⁺⁺ ⟹ (fApp f⁺⁺⁺⁺ k⁺⁺⁺ x⁺ ⟹ (fApp f⁺⁺⁺⁺ s⁺⁺ y ⟹
          fApp E⁺⁺⁺⁺⁺⁺ x⁺ y)))))))
lemma realize_fDcReal : (fDcReal (n := n)).Realize v xs ↔
    DCReal M := by
  simp [-forall_exists_index, fDcReal, DCReal]

/-- `DC_ℝ`, as a first-order sentence. -/
def dcRealSentence : setLang.Sentence := fDcReal
theorem realize_dcRealSentence :
    M ⊨ dcRealSentence ↔ DCReal M := realize_fDcReal _ _

/-- The formula behind `ordinalDetSentence`, in any context. -/
def fOrdinalDet {n : ℕ} : Fml n :=
  fAll fun R => fAll fun γ => fAll fun S => fAll fun h => fAll fun B => fAll fun A =>
    fIsReals R⁺⁺⁺⁺⁺ ⟹ (fIsOrd γ⁺⁺⁺⁺ ⟹ ((fEx fun a => fMem a γ⁺⁺⁺⁺⁺) ⟹
    ((fEx fun g => fIsSurj g R⁺⁺⁺⁺⁺⁺ γ⁺⁺⁺⁺⁺) ⟹
    ((fAll fun p => fMem p S⁺⁺⁺⁺ ⇔ fIsPlay p γ⁺⁺⁺⁺⁺) ⟹
    (fIsFunc h⁺⁺ S⁺⁺⁺ R⁺⁺⁺⁺⁺ ⟹ (fIsCont h⁺⁺ S⁺⁺⁺ ⟹ (fSub B⁺ R⁺⁺⁺⁺⁺ ⟹
    ((fAll fun p => fMem p A⁺ ⇔ (fMem p S⁺⁺⁺⁺ ⊓
      fEx fun x => fApp h⁺⁺⁺⁺ p⁺ x ⊓ fMem x B⁺⁺⁺)) ⟹
    fDetermined γ⁺⁺⁺⁺ A))))))))
lemma realize_fOrdinalDet : (fOrdinalDet (n := n)).Realize v xs ↔
    OrdinalDet M := by
  simp [-forall_exists_index, fOrdinalDet, OrdinalDet]

/-- `<Θ`-determinacy, as a first-order sentence. -/
def ordinalDetSentence : setLang.Sentence := fOrdinalDet
theorem realize_ordinalDetSentence :
    M ⊨ ordinalDetSentence ↔ OrdinalDet M := realize_fOrdinalDet _ _

/-- The formula behind `allInfBorelSentence`, in any context. -/
def fAllInfBorel {n : ℕ} : Fml n :=
  fAll fun R => fAll fun A => fIsReals R⁺ ⟹ (fSub A R⁺ ⟹ fIsInfBorel R⁺ A)
lemma realize_fAllInfBorel : (fAllInfBorel (n := n)).Realize v xs ↔
    ∀ R A : M, IsReals R → Sub A R → IsInfBorel R A := by
  simp [-forall_exists_index, fAllInfBorel]

/-- Every set of reals is `∞`-Borel, as a first-order sentence. -/
def allInfBorelSentence : setLang.Sentence := fAllInfBorel
theorem realize_allInfBorelSentence :
    M ⊨ allInfBorelSentence ↔ ∀ R A : M, IsReals R → Sub A R → IsInfBorel R A :=
  realize_fAllInfBorel _ _

/-- `AD⁺`, as a first-order sentence. -/
def adPlusSentence : setLang.Sentence :=
  dcRealSentence ⊓ (allInfBorelSentence ⊓ ordinalDetSentence)
theorem realize_adPlusSentence : M ⊨ adPlusSentence ↔ ADPlusAxiom M := by
  rw [ADPlusAxiom, ← realize_dcRealSentence, ← realize_allInfBorelSentence,
    ← realize_ordinalDetSentence]
  simp [adPlusSentence, Sentence.Realize, Formula.Realize]

/-- The formula behind `allSuslinSentence`, in any context. -/
def fAllSuslin {n : ℕ} : Fml n :=
  fAll fun R => fAll fun A => fIsReals R⁺ ⟹ (fSub A R⁺ ⟹ fIsSuslin R⁺ A)
lemma realize_fAllSuslin : (fAllSuslin (n := n)).Realize v xs ↔
    AllSuslin M := by
  simp [-forall_exists_index, fAllSuslin, AllSuslin]

/-- Every set of reals is Suslin, as a first-order sentence. -/
def allSuslinSentence : setLang.Sentence := fAllSuslin
theorem realize_allSuslinSentence :
    M ⊨ allSuslinSentence ↔ AllSuslin M := realize_fAllSuslin _ _

/-- The formula behind `allSuslinBelowThetaSentence`, in any context. -/
def fAllSuslinBelowTheta {n : ℕ} : Fml n :=
  fAll fun R => fAll fun A => fIsReals R⁺ ⟹ (fSub A R⁺ ⟹ fIsSuslinBelowTheta R⁺ A)
lemma realize_fAllSuslinBelowTheta : (fAllSuslinBelowTheta (n := n)).Realize v xs ↔
    AllSuslinBelowTheta M := by
  simp [-forall_exists_index, fAllSuslinBelowTheta, AllSuslinBelowTheta]

/-- Every set of reals is `κ`-Suslin for some `κ < Θ`, as a first-order sentence. -/
def allSuslinBelowThetaSentence : setLang.Sentence := fAllSuslinBelowTheta
theorem realize_allSuslinBelowThetaSentence :
    M ⊨ allSuslinBelowThetaSentence ↔ AllSuslinBelowTheta M := realize_fAllSuslinBelowTheta _ _

/-- The conclusion of the main statement, as a first-order sentence. -/
def conclusionSentence : setLang.Sentence := allSuslinSentence ⊓ adPlusSentence

theorem realize_conclusionSentence :
    M ⊨ conclusionSentence ↔ AllSuslin M ∧ ADPlusAxiom M := by
  rw [← realize_allSuslinSentence, ← realize_adPlusSentence]
  simp [conclusionSentence, Sentence.Realize, Formula.Realize]

/-- The main statement says exactly that `ZF + AD_ℝ` semantically entails the conclusion. -/
theorem mainStatement_iff_models :
    MainStatement.{0} ↔ (ZF ∪ {adRealSentence}) ⊨ᵇ conclusionSentence := by
  rw [Theory.models_sentence_iff]
  constructor
  · intro h M
    have hM : (M : Type) ⊨ ZF ∪ {adRealSentence} := M.is_model
    rw [Theory.model_union_iff, Theory.model_singleton_iff] at hM
    exact realize_conclusionSentence.2 (h M hM.1 (realize_adRealSentence.1 hM.2))
  · intro h M _ _ hZF hAD
    have : M ⊨ ZF ∪ {adRealSentence} := by
      rw [Theory.model_union_iff, Theory.model_singleton_iff]
      exact ⟨hZF, realize_adRealSentence.2 hAD⟩
    exact realize_conclusionSentence.1 (h (Theory.ModelType.of _ M))

/-- The choice of Lean universe is irrelevant: the statement for structures in `Type` implies it
for structures in every universe. -/
theorem MainStatement.of_zero (h : MainStatement.{0}) : MainStatement.{u} := by
  intro M _ _ hZF hAD
  have : M ⊨ ZF ∪ {adRealSentence} := by
    rw [Theory.model_union_iff, Theory.model_singleton_iff]
    exact ⟨hZF, realize_adRealSentence.2 hAD⟩
  exact realize_conclusionSentence.1 ((mainStatement_iff_models.1 h).realize_sentence M)

end ADPlus
