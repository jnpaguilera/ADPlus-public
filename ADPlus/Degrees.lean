import ADPlus.DegreeSystem
import ADPlus.KDefProject
import ADPlus.DependentChoice

/-!
# Reducibility, cones and pointed functions

Let `F` be a degree system. `RLe F x y` says `x = F_e(y)` for some `e`. The cone above `r` is the
set of reals `y` with `RLe F r y`. A property of reals is *cofinal* if it holds somewhere in every
cone, and holds *on a cone* if it holds at every member of some cone.

* `IsDegSys.exists_pointed`: under `AD`, for every cofinal property `P` there is a real `t` such
  that for every `u`, the real `LII c t u` has the property and computes `u`. This is the
  manuscript's Lemma `pointed`.
* `IsDegSys.cone_or`: under `AD`, an invariant property holds on a cone, or fails on a cone.
* `IsDegSys.cone_forall`: with countable choice for reals, countably many cones have a common
subcone. -/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- `x` is reducible to `y`. -/
def RLe (F x y : M) : Prop := ∃ e ∈ (ω : M), rev F e y = x

instance rLe_definable : ℒₛₑₜ-relation₃[M] RLe := by unfold RLe; definability

instance {K : Set M} : KFun₃ K (rev : M → M → M → M) := by unfold rev; kdefinability

instance {K : Set M} : KDef₃ K (RLe : M → M → M → Prop) := by unfold RLe; kdefinability

/-- `P` holds at some member of every cone. -/
def Cofinal (F : M) (P : M → Prop) : Prop :=
  ∀ r ∈ (ω : M) ^ (ω : M), ∃ x ∈ (ω : M) ^ (ω : M), RLe F r x ∧ P x

/-- `P` holds at all members of some cone. -/
def OnCone (F : M) (P : M → Prop) : Prop :=
  ∃ r ∈ (ω : M) ^ (ω : M), ∀ x ∈ (ω : M) ^ (ω : M), RLe F r x → P x

/-- **Countable choice for reals**, from `DC_ℝ`. -/
theorem DCReal.exists_seq (h : DCReal M) (Q : M → M → Prop) (hQ : ℒₛₑₜ-relation Q)
    (hex : ∀ n ∈ (ω : M), ∃ r, Q n r) (hr : ∀ n r, Q n r → r ∈ (ω : M) ^ (ω : M)) :
    ∃ f ∈ ((ω : M) ^ (ω : M)) ^ (ω : M), ∀ n ∈ (ω : M), Q n (f ‘ n) := by
  classical
  obtain ⟨j, hj⟩ := exists_coding_seq (M := M)
  -- a pair `⟨n, z⟩` such that `z` codes suitable reals for all `m ≤ n`
  obtain ⟨X, hX⟩ := separation_exists ((ω : M) ×ˢ ((ω : M) ^ (ω : M)))
    (fun p => ∀ m ∈ succ (kpair.π₁ p), Q m (nth j (kpair.π₂ p) m)) (by clear * - hQ; definability)
  have hX' : ∀ n z, ⟨n, z⟩ₖ ∈ X ↔ (n ∈ (ω : M) ∧ z ∈ (ω : M) ^ (ω : M)) ∧ ∀ m ∈ succ n,
      Q m (nth j z m) :=
    fun n z => by rw [hX]; simp only [kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  -- extending such a pair
  have hext : ∀ n ∈ (ω : M), ∀ z ∈ (ω : M) ^ (ω : M), (∀ m ∈ n, Q m (nth j z m)) →
      ∃ z' ∈ (ω : M) ^ (ω : M), ∀ m ∈ succ n, Q m (nth j z' m) := fun n hn z hz hzn => by
    obtain ⟨r, hrn⟩ := hex n hn
    obtain ⟨g, hg, hgr⟩ := exists_graph (X := (ω : M)) (Y := (ω : M) ^ (ω : M))
      (fun m => if m = n then r else nth j z m) (by
        change ℒₛₑₜ-relation (fun y m : M => y = if m = n then r else nth j z m)
        simp only [eq_ite_iff]; clear * -; definability) fun m hm => by
        split_ifs
        · exact hr n r hrn
        · exact nth_mem hj hz hm
    obtain ⟨z', hz', h'⟩ := exists_code hj hg
    refine ⟨z', hz', fun m hm => ?_⟩
    have hmω := subset_omega_of_mem _ (ω_succ_closed hn) m hm
    rw [h' m hmω, value_eq hg ((hgr _ _).2 ⟨hmω, rfl⟩)]
    rcases mem_succ_iff.1 hm with rfl | hm
    · simpa using hrn
    · have hne : m ≠ n := fun h => mem_irrefl n (h ▸ hm)
      rw [ite_eq_right hne]; exact hzn m hm
  obtain ⟨E, hE⟩ := separation_exists (X ×ˢ X)
    (fun p => kpair.π₁ (kpair.π₂ p) = succ (kpair.π₁ (kpair.π₁ p))) (by clear * -; definability)
  obtain ⟨z₀, hz₀, h₀⟩ := hext 0 zero_mem_ω (identity ω) (identity_mem_function ω) fun m hm =>
    absurd hm (by simp [zero_def])
  obtain ⟨f, hf, hfE⟩ := h.chain ((isRealImage_omega.prod isRealImage_reals).mono fun p hp =>
      ((hX p).1 hp).1)
    E ⟨_, (hX' _ _).2 ⟨⟨zero_mem_ω, hz₀⟩, h₀⟩⟩ fun p hp => by
      obtain ⟨n, hn, z, hz, rfl⟩ := mem_prod_iff.1 ((hX p).1 hp).1
      obtain ⟨z', hz', h'⟩ := hext (succ n) (ω_succ_closed hn) z hz ((hX' _ _).1 hp).2
      have hp' := (hX' _ _).2 ⟨⟨ω_succ_closed hn, hz'⟩, h'⟩
      exact ⟨_, hp', (hE _).2 ⟨kpair_mem_iff.2 ⟨hp, hp'⟩, by simp⟩⟩
  have hfn : ∀ n ∈ (ω : M), n ∈ succ (kpair.π₁ (f ‘ n)) := by
    apply naturalNumber_induction
    · clear * -; definability
    · obtain ⟨m, hm, z, -, hp⟩ := mem_prod_iff.1 ((hX _).1 (value_mem hf zero_mem_ω)).1
      rw [hp, kpair.π₁_kpair]
      have := IsOrdinal.nat (ω_succ_closed hm)
      exact IsOrdinal.empty_mem_iff_nonempty.2 ⟨m, mem_succ_self m⟩
    · intro n hn ih
      have h' := ((hE _).1 (hfE n hn)).2
      simp only [kpair.π₁_kpair, kpair.π₂_kpair] at h'
      obtain ⟨m, hm, z, -, hp⟩ := mem_prod_iff.1 ((hX _).1 (value_mem hf hn)).1
      rw [hp, kpair.π₁_kpair] at ih h'
      rw [h']
      have h₁ := IsOrdinal.nat hn
      have h₂ := IsOrdinal.nat (ω_succ_closed hm)
      have h₃ := IsOrdinal.nat (ω_succ_closed (ω_succ_closed hm))
      have h₄ := IsOrdinal.nat (ω_succ_closed hn)
      refine mem_succ_iff.2 (IsOrdinal.subset_iff.1 fun x hx => ?_)
      rcases mem_succ_iff.1 hx with rfl | hx
      · exact ih
      · exact h₂.transitive _ ih _ hx
  obtain ⟨g, hg, hgr⟩ := exists_graph (X := (ω : M)) (Y := (ω : M) ^ (ω : M))
    (fun n => nth j (kpair.π₂ (f ‘ n)) n) (by clear * -; definability) fun n hn => by
      obtain ⟨m, -, z, hz, hp⟩ := mem_prod_iff.1 ((hX _).1 (value_mem hf hn)).1
      rw [hp, kpair.π₂_kpair]; exact nth_mem hj hz hn
  exact ⟨g, hg, fun n hn => by
    rw [value_eq hg ((hgr _ _).2 ⟨hn, rfl⟩)]
    exact ((hX _).1 (value_mem hf hn)).2 n (hfn n hn)⟩

namespace IsDegSys

variable {j c F : M} (h : IsDegSys j c F)

include h

lemma rev_mem {e x : M} (he : e ∈ (ω : M)) (hx : x ∈ (ω : M) ^ (ω : M)) :
    rev F e x ∈ (ω : M) ^ (ω : M) := (h.cont e he).mem x hx

lemma mem_of_le {x y : M} (hy : y ∈ (ω : M) ^ (ω : M)) (hxy : RLe F x y) : x ∈ (ω : M) ^ (ω : M) :=
    by
  obtain ⟨e, he, rfl⟩ := hxy; exact h.rev_mem he hy

lemma refl {x : M} (hx : x ∈ (ω : M) ^ (ω : M)) : RLe F x x := by
  obtain ⟨k, hk, h'⟩ := h.id; exact ⟨k, hk, h' x hx⟩

lemma trans {x y z : M} (hz : z ∈ (ω : M) ^ (ω : M)) (hxy : RLe F x y) (hyz : RLe F y z)
    : RLe F x z := by
  obtain ⟨e, he, rfl⟩ := hxy
  obtain ⟨d, hd, rfl⟩ := hyz
  obtain ⟨k, hk, h'⟩ := h.comp e he d hd
  exact ⟨k, hk, h' z hz⟩

lemma rpair_le {x y z : M} (hz : z ∈ (ω : M) ^ (ω : M)) (hx : RLe F x z) (hy : RLe F y z) :
    RLe F (rpair j x y) z := by
  obtain ⟨e, he, rfl⟩ := hx
  obtain ⟨d, hd, rfl⟩ := hy
  obtain ⟨k, hk, h'⟩ := h.pair e he d hd
  exact ⟨k, hk, h' z hz⟩

lemma nth_le {z n : M} (hz : z ∈ (ω : M) ^ (ω : M)) (hn : n ∈ (ω : M)) : RLe F (ADPlus.nth j z n)
    z := by
  obtain ⟨e, he, h₁⟩ := h.id
  obtain ⟨k, hk, h'⟩ := h.nth e he n hn
  exact ⟨k, hk, by rw [h' z hz, h₁ z hz]⟩

lemma le_rpair {x y : M} (hx : x ∈ (ω : M) ^ (ω : M)) (hy : y ∈ (ω : M) ^ (ω : M)) :
    RLe F x (rpair j x y) ∧ RLe F y (rpair j x y) := by
  have hz := rpair_mem h.coding hx hy
  have h₀ := h.nth_le hz zero_mem_ω
  have h₁ := h.nth_le hz one_mem_ω
  rw [nth_rpair₀ h.coding hx hy] at h₀
  rw [nth_rpair₁ h.coding hx hy] at h₁
  exact ⟨h₀, h₁⟩

lemma LI_le {s w z : M} (hz : z ∈ (ω : M) ^ (ω : M)) (hs : RLe F s z) (hw : RLe F w z) :
    RLe F (ADPlus.LI c s w) z := by
  obtain ⟨e, he, rfl⟩ := hs
  obtain ⟨d, hd, rfl⟩ := hw
  obtain ⟨k, hk, h'⟩ := h.LI e he d hd
  exact ⟨k, hk, h' z hz⟩

lemma LII_le {s w z : M} (hz : z ∈ (ω : M) ^ (ω : M)) (hs : RLe F s z) (hw : RLe F w z) :
    RLe F (ADPlus.LII c s w) z := by
  obtain ⟨e, he, rfl⟩ := hs
  obtain ⟨d, hd, rfl⟩ := hw
  obtain ⟨k, hk, h'⟩ := h.LII e he d hd
  exact ⟨k, hk, h' z hz⟩

/-- **Continuous reading on a cofinal set.** -/
theorem exists_pointed (hM : M ⊨ ZF) (hAD : AD M) (P : M → Prop) (hP : ℒₛₑₜ-predicate P)
    (hcof : Cofinal F P) : ∃ t ∈ (ω : M) ^ (ω : M), ∀ u ∈ (ω : M) ^ (ω : M),
      ADPlus.LII c t u ∈ (ω : M) ^ (ω : M) ∧ P (ADPlus.LII c t u) ∧ RLe F u (ADPlus.LII c t u) := by
  rcases hAD.functional hM h.seq h.inj (fun x y => ¬ (P y ∧ RLe F x y))
    (by clear * - hP; definability) with ⟨s, hs, hw⟩ | ⟨t, ht, hw⟩
  · obtain ⟨y, hy, hsy, hPy⟩ := hcof s hs
    exact absurd ⟨hPy, h.LI_le hy hsy (h.refl hy)⟩ (hw y hy).2
  · exact ⟨t, ht, fun u hu => ⟨(hw u hu).1, not_not.1 (hw u hu).2⟩⟩

/-- Above `t`, the response `LII c t u` is equivalent to `u`. -/
lemma LII_equiv {t u : M} (hu : u ∈ (ω : M) ^ (ω : M)) (ht : RLe F t u) : RLe F (ADPlus.LII c t u)
    u :=
  h.LII_le hu ht (h.refl hu)

omit h in
lemma not_cofinal_iff {P : M → Prop} : ¬ Cofinal F P ↔ OnCone F fun x => ¬ P x := by
  simp only [Cofinal, OnCone, not_forall, not_exists, not_and, exists_prop]

/-- **An invariant property holds on a cone or fails on a cone.** -/
theorem cone_or (hM : M ⊨ ZF) (hAD : AD M) (P : M → Prop) (hP : ℒₛₑₜ-predicate P)
    (hinv : ∀ x ∈ (ω : M) ^ (ω : M), ∀ y ∈ (ω : M) ^ (ω : M), RLe F x y → RLe F y x → P x → P y) :
    OnCone F P ∨ OnCone F fun x => ¬ P x := by
  by_cases hc : Cofinal F P
  · obtain ⟨t, ht, h'⟩ := h.exists_pointed hM hAD P hP hc
    exact .inl ⟨t, ht, fun x hx htx => hinv _ (h' x hx).1 x hx (h.LII_equiv hx htx) (h' x hx).2.2
      (h' x hx).2.1⟩
  · exact .inr (not_cofinal_iff.1 hc)

/-- Two cones have a common subcone. -/
lemma cone_and {P Q : M → Prop} (hP : OnCone F P) (hQ : OnCone F Q) :
    OnCone F fun x => P x ∧ Q x := by
  obtain ⟨r, hr, h₁⟩ := hP
  obtain ⟨s, hs, h₂⟩ := hQ
  have h' := h.le_rpair hr hs
  exact ⟨_, rpair_mem h.coding hr hs, fun x hx hle =>
    ⟨h₁ x hx (h.trans hx h'.1 hle), h₂ x hx (h.trans hx h'.2 hle)⟩⟩

omit h in
lemma _root_.ADPlus.OnCone.mono {P Q : M → Prop} (hP : OnCone F P)
    (hPQ : ∀ x ∈ (ω : M) ^ (ω : M), P x → Q x) : OnCone F Q := by
  obtain ⟨r, hr, h₁⟩ := hP; exact ⟨r, hr, fun x hx hrx => hPQ x hx (h₁ x hx hrx)⟩

omit h in
/-- A cone meets every cofinal property. -/
lemma exists_of_cofinal {P Q : M → Prop} (hP : Cofinal F P) (hQ : OnCone F Q) :
    ∃ x ∈ (ω : M) ^ (ω : M), P x ∧ Q x := by
  obtain ⟨r, hr, h₁⟩ := hQ
  obtain ⟨x, hx, hrx, hPx⟩ := hP r hr
  exact ⟨x, hx, hPx, h₁ x hx hrx⟩

/-- A property that holds on a cone is cofinal. -/
lemma cofinal_of_onCone {P : M → Prop} (hP : OnCone F P) : Cofinal F P := fun s hs => by
  obtain ⟨r, hr, h₁⟩ := hP
  have h' := h.le_rpair hr hs
  exact ⟨_, rpair_mem h.coding hr hs, h'.2, h₁ _ (rpair_mem h.coding hr hs) h'.1⟩

/-- **Countably many cones have a common subcone**, by countable choice for reals. -/
theorem cone_forall (hDC : DCReal M) (P : M → M → Prop) (hP : ℒₛₑₜ-relation P)
    (hc : ∀ n ∈ (ω : M), OnCone F (P n)) : OnCone F fun x => ∀ n ∈ (ω : M), P n x := by
  have hPc : ℒₛₑₜ-relation (fun n r : M => r ∈ (ω : M) ^ (ω : M) ∧
      ∀ x ∈ (ω : M) ^ (ω : M), RLe F r x → P n x) := by clear * - hP; definability
  obtain ⟨f, hf, h'⟩ := hDC.exists_seq _ hPc (fun n hn => (hc n hn).imp fun r hr => ⟨hr.1, hr.2⟩)
    fun _ _ h => h.1
  obtain ⟨z, hz, hzn⟩ := exists_code h.coding hf
  refine ⟨z, hz, fun x hx hzx n hn => (h' n hn).2 x hx (h.trans hx ?_ hzx)⟩
  rw [← hzn n hn]; exact h.nth_le hz hn

end IsDegSys

end ADPlus
