import ADPlus.SuslinScale

/-!
# Integration of the canonical strategies

Let `π` map the reals onto `γ`. If player I wins the game on `π[s]` with payoff `A` for almost all
countable closed sets `s` of reals, then player I wins the game on `γ` with payoff `A`
(`ADReal.integrate`): by Solovay's normal measure, for each position `t` the least best move at `t`
in the game on `π[s]` is the same for almost all `s`.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### The sets `π[s]` -/

section image
variable {γ π s : M} (hπ : π ∈ γ ^ ((ω : M) ^ (ω : M)))
include hπ

lemma mem_image_iff' (hs : s ⊆ (ω : M) ^ (ω : M)) {ξ : M} :
    ξ ∈ image π s ↔ ∃ r ∈ s, π ‘ r = ξ := by
  rw [image, mem_range_iff]
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨h₁, h₂⟩ := kpair_mem_restrict_iff.1 hr
    exact ⟨r, h₂, value_eq hπ h₁⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r, kpair_mem_restrict_iff.2 ⟨kpair_value_mem hπ (hs r hr), hr⟩⟩

lemma image_sub (hs : s ⊆ (ω : M) ^ (ω : M)) : image π s ⊆ γ := fun ξ hξ => by
  obtain ⟨r, hr, rfl⟩ := (mem_image_iff' hπ hs).1 hξ
  exact value_mem hπ (hs r hr)

lemma image_enumerates (hs : s ⊆ (ω : M) ^ (ω : M)) (he : ∃ e : M, Enumerates e s) :
    ∃ e : M, Enumerates e (image π s) := by
  obtain ⟨e, he, hes⟩ := he
  have he' := mem_function_of_mem_function_of_subset he hs
  have hv : ∀ n ∈ (ω : M), (compose e π) ‘ n = π ‘ (e ‘ n) := fun n hn => value_compose he' hπ hn
  refine ⟨compose e π, mem_function_of_values (IsFunction.of_mem (compose_function he' hπ))
    (domain_eq_of_mem_function (compose_function he' hπ)) fun n hn => ?_, fun ξ hξ => ?_⟩
  · rw [hv n hn]; exact (mem_image_iff' hπ hs).2 ⟨_, value_mem he hn, rfl⟩
  · obtain ⟨r, hr, rfl⟩ := (mem_image_iff' hπ hs).1 hξ
    obtain ⟨n, hn, rfl⟩ := hes r hr
    exact ⟨n, hn, hv n hn⟩

/-- A sequence of elements of `γ` is a sequence of elements of `π[s]` for almost all `s`. -/
lemma alm_play (hM : M ⊨ ZF) (hR : ADReal M) {j c F x : M} (h : IsDegSys j c F)
    (hsurj : ∀ ξ ∈ γ, ∃ r ∈ (ω : M) ^ (ω : M), π ‘ r = ξ) (hx : x ∈ γ ^ (ω : M)) :
    Alm j F fun s => x ∈ (image π s) ^ (ω : M) := by
  refine (h.alm_nat hM hR (fun s n => x ‘ n ∈ image π s) (by definability) fun n hn => ?_).mono
    fun s _ h' => mem_function_of_values (IsFunction.of_mem hx) (domain_eq_of_mem_function hx) h'
  obtain ⟨r, hr, hrx⟩ := hsurj _ (value_mem hx hn)
  exact (IsDegSys.alm_mem hr).mono fun s hs hrs => (mem_image_iff' hπ hs.sub).2 ⟨r, hrs, hrx⟩

end image

/-! ### Least best moves -/

/-- The position `u` of length `2k + 1` is a best one with the least last move. -/
def LeastBest (Y A φ d k u : M) : Prop := Best Y A φ d k u ∧
  ∀ v, v ↾ (d ‘ k) = u ↾ (d ‘ k) → Best Y A φ d k v → v ‘ (d ‘ k) ∉ u ‘ (d ‘ k)

/-- `ξ` is the least best move after the position `t` of length `2k`. -/
def LeastMove (Y A φ d k t ξ : M) : Prop :=
  ∃ u, u ↾ (d ‘ k) = t ∧ u ‘ (d ‘ k) = ξ ∧ LeastBest Y A φ d k u

lemma best_kdefinable (A φ d : M) :
    KDef₃ (Set.univ : Set M) (fun Y k u => Best Y A φ d k u) := by
  have h₁ := followsF_kdefinable (M := M)
  have h₂ := winF_kdefinable A φ
  have h₃ := kelem_univ A; have h₄ := kelem_univ φ; have h₅ := kelem_univ d
  have h₆ := posI_kdefinable A; have h₇ := kelem_univ (evens : M)
  unfold Best WonF
  refine .and (.and ?_ ?_) ?_
  · kdefinability
  · exact KDef₃.comp (P := fun Y n t => PosI Y A n t) (by kdefinability) (by kdefinability)
      (by kdefinability)
  · refine .all (.imp ?_ (.imp ?_ (.imp ?_ ?_)))
    · kdefinability
    · kdefinability
    · exact KDef₃.comp (P := fun Y n t => PosI Y A n t) (by kdefinability) (by kdefinability)
        (by kdefinability)
    · kdefinability

lemma leastMove_kdefinable (A φ d : M) :
    KDef₄ (Set.univ : Set M) (fun Y k t ξ => LeastMove Y A φ d k t ξ) := by
  have h₀ := best_kdefinable A φ d
  have h₃ := kelem_univ A; have h₄ := kelem_univ φ; have h₅ := kelem_univ d
  unfold LeastMove LeastBest
  have : ∀ B : M → M → M → Prop, KDef₃ (Set.univ : Set M) B →
      KDef₄ (Set.univ : Set M) (fun Y k t ξ => ∃ u, u ↾ (d ‘ k) = t ∧ u ‘ (d ‘ k) = ξ ∧
        B Y k u ∧ ∀ v, v ↾ (d ‘ k) = u ↾ (d ‘ k) → B Y k v → v ‘ (d ‘ k) ∉ u ‘ (d ‘ k)) := by
    intro B hB; kdefinability
  exact this _ h₀

lemma exists_leastMove {γ Y A φ d k u : M} (hγ : IsOrdinal γ) (hY : Y ⊆ γ) (h : Best Y A φ d k u) :
    ∃ ξ ∈ Y, LeastMove Y A φ d k (u ↾ (d ‘ k)) ξ := by
  have hB := KDef.definable (best_kdefinable A φ d)
  obtain ⟨S, hS⟩ := separation_exists (Y ^ (succ (d ‘ k)) : M)
    (fun v => v ↾ (d ‘ k) = u ↾ (d ‘ k) ∧ Best Y A φ d k v) (by clear * - hB; definability)
  have hval : ∀ v ∈ S, v ‘ (d ‘ k) ∈ Y := fun v hv =>
    value_mem ((hS v).1 hv).1 (mem_succ_self _)
  obtain ⟨v, hv, hmin⟩ := exists_least_value (S := S) (fun v => v ‘ (d ‘ k))
    (by clear * -; definability) (fun v hv => IsOrdinal.of_mem (hY _ (hval v hv)))
    ⟨u, (hS u).2 ⟨h.1.1, rfl, h⟩⟩
  obtain ⟨-, hvu, hvb⟩ := (hS v).1 hv
  exact ⟨_, hval v hv, v, hvu, rfl, hvb, fun v' hv' hb =>
    hmin v' ((hS v').2 ⟨hb.1.1, hv'.trans hvu, hb⟩)⟩

lemma LeastMove.unique {γ Y A φ d k t ξ ξ' : M} (hγ : IsOrdinal γ) (hY : Y ⊆ γ)
    (h : LeastMove Y A φ d k t ξ) (h' : LeastMove Y A φ d k t ξ') : ξ = ξ' := by
  obtain ⟨u, hu, rfl, hb, hmin⟩ := h
  obtain ⟨v, hv, rfl, hb', hmin'⟩ := h'
  have h₁ := hmin v (hv.trans hu.symm) hb'
  have h₂ := hmin' u (hu.trans hv.symm) hb
  have := IsOrdinal.of_mem (hY _ (value_mem hb.1.1 (mem_succ_self _)))
  have := IsOrdinal.of_mem (hY _ (value_mem hb'.1.1 (mem_succ_self _)))
  rcases IsOrdinal.mem_trichotomy (α := u ‘ (d ‘ k)) (β := v ‘ (d ‘ k)) with h | h | h
  exacts [absurd h h₂, h, absurd h h₁]

/-- A definable partial function on `X` with values in `Y` extends to a function in `M`. -/
lemma exists_fun_of_rel {X Y a : M} (V : M → M → Prop) (hV : ℒₛₑₜ-relation V) (ha : a ∈ Y)
    (hmem : ∀ x ∈ X, ∀ y, V x y → y ∈ Y) (hu : ∀ x ∈ X, ∀ y y', V x y → V x y' → y = y') :
    ∃ S ∈ Y ^ X, ∀ x ∈ X, ∀ y, V x y → S ‘ x = y := by
  obtain ⟨S, hS⟩ := separation_exists (X ×ˢ Y) (fun p => V (kpair.π₁ p) (kpair.π₂ p) ∨
    ((¬ ∃ y, V (kpair.π₁ p) y) ∧ kpair.π₂ p = a)) (by clear * - hV; definability)
  have hS' : ∀ x y, ⟨x, y⟩ₖ ∈ S ↔ (x ∈ X ∧ y ∈ Y) ∧ (V x y ∨ ((¬ ∃ y, V x y) ∧ y = a)) :=
    fun x y => by rw [hS, kpair_mem_iff]; simp only [kpair.π₁_kpair, kpair.π₂_kpair]
  have hSf : S ∈ Y ^ X := by
    refine mem_function.intro (fun p hp => ((hS p).1 hp).1) fun x hx => ?_
    by_cases h : ∃ y, V x y
    · obtain ⟨y, hy⟩ := h
      refine ⟨y, (hS' _ _).2 ⟨⟨hx, hmem x hx y hy⟩, .inl hy⟩, fun y' hy' => ?_⟩
      rcases ((hS' _ _).1 hy').2 with h' | ⟨h', -⟩
      exacts [hu x hx _ _ h' hy, absurd ⟨y, hy⟩ h']
    · refine ⟨a, (hS' _ _).2 ⟨⟨hx, ha⟩, .inr ⟨h, rfl⟩⟩, fun y' hy' => ?_⟩
      rcases ((hS' _ _).1 hy').2 with h' | ⟨-, h'⟩
      exacts [absurd ⟨y', h'⟩ h, h']
  exact ⟨S, hSf, fun x hx y hy => value_eq hSf ((hS' _ _).2 ⟨⟨hx, hmem x hx y hy⟩, .inl hy⟩)⟩

lemma IsDbl.inj {d k l : M} (hd : IsDbl d) (hk : k ∈ (ω : M)) (hl : l ∈ (ω : M))
    (h : d ‘ k = d ‘ l) : k = l := by
  have := IsOrdinal.nat hk; have := IsOrdinal.nat hl
  have key : ∀ {k l : M}, l ∈ (ω : M) → k ∈ l → d ‘ k ≠ d ‘ l := fun {k l} hl hkl he => by
    have h₁ := hd.lt l hl k hkl
    rw [← he] at h₁
    have := IsOrdinal.nat (hd.mem_ω (subset_omega_of_mem l hl k hkl))
    exact mem_irrefl _ (IsOrdinal.toIsTransitive.transitive _ h₁ _ (mem_succ_self _))
  rcases IsOrdinal.mem_trichotomy (α := k) (β := l) with h' | h' | h'
  exacts [absurd h (key hl h'), h', absurd h.symm (key hk h')]

/-! ### The strategy on `γ` -/

/-- The strategy on `γ` that plays the move that is the least best one for almost all `s`. -/
lemma exists_integral {j c F γ π A φ d : M}
    (h : IsDegSys j c F) (hγ : IsOrdinal γ) (hne : ∃ a, a ∈ γ) (hπ : π ∈ γ ^ ((ω : M) ^ (ω : M)))
    (hd : IsDbl d) : ∃ S ∈ γ ^ finSeq γ, ∀ k ∈ (ω : M), ∀ t ∈ γ ^ (d ‘ k), ∀ ξ ∈ γ,
      (Alm j F fun s => LeastMove (image π s) A φ d k t ξ) → S ‘ t = ξ := by
  obtain ⟨a, ha⟩ := hne
  have hdef : ℒₛₑₜ-relation (fun t ξ => ξ ∈ γ ∧ ∃ k ∈ (ω : M), domain t = d ‘ k ∧
      Alm j F fun s => LeastMove (image π s) A φ d k t ξ) := by
    have h₀ := leastMove_kdefinable A φ d
    have h₁ := kelem_univ j; have h₂ := kelem_univ F; have h₃ := kelem_univ γ
    have h₄ := kelem_univ d; have h₅ := kelem_univ π
    have h₆ : KDef₄ (Set.univ : Set M) (fun k t ξ s => LeastMove (image π s) A φ d k t ξ) :=
      KDef₄.comp (P := fun Y k t ξ => LeastMove Y A φ d k t ξ) (by kdefinability)
        (by kdefinability) (by kdefinability) (by kdefinability)
    have : KDef₃ (Set.univ : Set M)
        (fun k t ξ => Alm j F fun s => LeastMove (image π s) A φ d k t ξ) := by
      unfold Alm
      generalize hB : (fun k t ξ s => LeastMove (image π s) A φ d k t ξ) = B at h₆
      have e : ∀ k t ξ s, LeastMove (image π s) A φ d k t ξ ↔ B k t ξ s := fun k t ξ s => by
        rw [← hB]
      simp only [e]; clear * - h₁ h₂ h₆; kdefinability
    generalize hB : (fun k t ξ => Alm j F fun s => LeastMove (image π s) A φ d k t ξ) = B at this
    have e : ∀ k t ξ, (Alm j F fun s => LeastMove (image π s) A φ d k t ξ) ↔ B k t ξ :=
      fun k t ξ => by rw [← hB]
    simp only [e]
    refine KDef.definable (K := Set.univ) (k := 2) ?_
    clear * - h₃ h₄ this; kdefinability
  obtain ⟨S, hS, hSv⟩ := exists_fun_of_rel (X := finSeq γ) _ hdef ha (fun _ _ _ h' => h'.1)
    fun t _ ξ ξ' ⟨_, k, hk, hkd, h₁⟩ ⟨_, k', hk', hkd', h₂⟩ => by
      obtain rfl := hd.inj hk hk' (hkd.symm.trans hkd')
      by_contra hne
      exact h.alm_false ((h.alm_and h₁ h₂).mono fun s hs ⟨h₁, h₂⟩ =>
        hne (h₁.unique hγ (image_sub hπ hs.sub) h₂))
  exact ⟨S, hS, fun k hk t ht ξ hξ h' => hSv t (mem_finSeq_iff.2 ⟨_, hd.mem_ω hk, ht⟩) ξ
    ⟨hξ, k, hk, domain_eq_of_mem_function ht, h'⟩⟩

/-- The property of `s` that is integrated: if there is a best move at `x ↾ 2k`, then `x(2k)` is
one. -/
lemma bestAt_kdefinable (A φ d π x : M) : KDef₂ (Set.univ : Set M) (fun s k =>
      ∃ u, u ↾ (d ‘ k) = x ↾ (d ‘ k) ∧ Best (image π s) A φ d k u) ∧
    KDef₂ (Set.univ : Set M) (fun s k => Best (image π s) A φ d k (x ↾ (succ (d ‘ k)))) := by
  have h₀ := best_kdefinable A φ d
  have h₁ := kelem_univ x; have h₂ := kelem_univ d; have h₃ := kelem_univ π
  constructor
  · refine .exs (.and ?_ ?_)
    · kdefinability
    · exact KDef₃.comp (P := fun Y k u => Best Y A φ d k u) (by kdefinability) (by kdefinability)
        (by kdefinability)
  · exact KDef₃.comp (P := fun Y k u => Best Y A φ d k u) (by kdefinability) (by kdefinability)
      (by kdefinability)

/-- If the play `x` follows the integrated strategy, then for almost all `s` the move `x(2k)` is a
best one in the game on `π[s]` if there is a best one. -/
lemma alm_best (hM : M ⊨ ZF) (hR : ADReal M) {j c F γ π A φ d S x k : M}
    (h : IsDegSys j c F) (hγ : IsOrdinal γ) (hπ : π ∈ γ ^ ((ω : M) ^ (ω : M))) (hd : IsDbl d)
    (hS : ∀ k ∈ (ω : M), ∀ t ∈ γ ^ (d ‘ k), ∀ ξ ∈ γ,
      (Alm j F fun s => LeastMove (image π s) A φ d k t ξ) → S ‘ t = ξ)
    (hx : x ∈ γ ^ (ω : M)) (hf : ∀ m ∈ (ω : M), m ∈ (evens : M) → x ‘ m = S ‘ (x ↾ m))
    (hk : k ∈ (ω : M)) : Alm j F fun s =>
      (∃ u, u ↾ (d ‘ k) = x ↾ (d ‘ k) ∧ Best (image π s) A φ d k u) →
        Best (image π s) A φ d k (x ↾ (succ (d ‘ k))) := by
  have hkd := hd.mem_ω hk
  have hdef : ℒₛₑₜ-predicate (fun s => ∃ u, u ↾ (d ‘ k) = x ↾ (d ‘ k) ∧
      Best (image π s) A φ d k u) := by
    have : ℒₛₑₜ-relation (fun k s => ∃ u, u ↾ (d ‘ k) = x ↾ (d ‘ k) ∧
        Best (image π s) A φ d k u) := KDef.definable
      (((bestAt_kdefinable A φ d π x).1.retraction ![1, 0]).of_iff fun v => by simp)
    exact Language.DefinableRel.comp (hP := this) (Language.DefinableFunction.const k)
      (Language.DefinableFunction.projection 0)
  rcases hR.alm_or hM (j := j) (F := F) _ hdef with h' | h'
  · -- the least best move is constant
    have hL := leastMove_kdefinable A φ d
    obtain ⟨r, hr, hr'⟩ := h.alm_const hM hR
      (fun s r => LeastMove (image π s) A φ d k (x ↾ (d ‘ k)) (π ‘ r)) (by
        have h₁ := kelem_univ x; have h₂ := kelem_univ d; have h₃ := kelem_univ π
        have h₄ := kelem_univ k
        exact KDef.definable (K := Set.univ) (KDef₄.comp
          (P := fun Y k t ξ => LeastMove Y A φ d k t ξ)
          (by kdefinability) (by kdefinability) (by kdefinability) (by kdefinability)))
      (h'.mono fun s hs ⟨u, hu, hub⟩ => by
        obtain ⟨ξ, hξ, hξm⟩ := exists_leastMove hγ (image_sub hπ hs.sub) hub
        obtain ⟨r, hr, rfl⟩ := (mem_image_iff' hπ hs.sub).1 hξ
        exact ⟨r, hr, hu ▸ hξm⟩)
    have hv : x ‘ (d ‘ k) = π ‘ r := by
      rw [hf _ hkd (hd.even hM k hk)]
      exact hS k hk _ (restrict_mem_function hx hkd) _ (value_mem hπ hr) hr'
    refine hr'.mono fun s hs hsr _ => ?_
    obtain ⟨u, hu, hur, hub, -⟩ := hsr
    have : u = x ↾ (succ (d ‘ k)) := by
      have hu' := mem_function_of_mem_function_of_subset hub.1.1 (image_sub hπ hs.sub)
      have hsub : d ‘ k ⊆ succ (d ‘ k) := fun z hz => mem_succ_iff.2 (.inr hz)
      refine seq_ext hu' (restrict_mem_function hx (hd.mem_ω' hk)) fun i hi => ?_
      rw [value_restrict hx (hd.mem_ω' hk) hi]
      rcases mem_succ_iff.1 hi with rfl | hi
      · rw [hur, hv]
      · rw [← value_restrict' hu' hsub hi, hu, value_restrict hx hkd hi]
    exact this ▸ hub
  · exact h'.mono fun s _ hs h'' => absurd h'' hs

/-- **Integration.** If player I wins the game on `π[s]` for almost all `s`, she wins the game on
`γ`. -/
theorem ADReal.integrate (hM : M ⊨ ZF) (hR : ADReal M) {j c F γ π A φ : M}
    (h : IsDegSys j c F) (hγ : IsOrdinal γ) (hne : ∃ a, a ∈ γ) (hπ : π ∈ γ ^ ((ω : M) ^ (ω : M)))
    (hsurj : ∀ ξ ∈ γ, ∃ r ∈ (ω : M) ^ (ω : M), π ‘ r = ξ) (hφ : IsScale γ A φ)
    (hwin : Alm j F fun s => PosI (image π s) A 0 ∅) :
    ∃ S ∈ γ ^ finSeq γ, ∀ x ∈ γ ^ (ω : M),
      (∀ m ∈ (ω : M), m ∈ (evens : M) → x ‘ m = S ‘ (x ↾ m)) → x ∈ A := by
  obtain ⟨d, hd⟩ := exists_isDbl (M := M)
  obtain ⟨S, hS, hSv⟩ := exists_integral (A := A) (φ := φ) h hγ hne hπ hd
  refine ⟨S, hS, fun x hx hf => ?_⟩
  have h₁ := h.alm_nat hM hR _ (KDef.definable ((bestAt_kdefinable A φ d π x).1.imp
    (bestAt_kdefinable A φ d π x).2)) fun k hk => alm_best hM hR h hγ hπ hd hSv hx hf hk
  have h₂ := alm_play hπ hM hR h hsurj hx
  by_contra hcon
  refine h.alm_false ((h.alm_and h₁ (h.alm_and h₂ hwin)).mono fun s hs ⟨h₁, h₂, h₃⟩ => hcon ?_)
  exact best_wins hM (hR.ad hM) (hR.dcReal hM) (image_enumerates hπ hs.sub hs.enum)
    (image_sub hπ hs.sub) hφ hd h₂ h₃ h₁

end ADPlus
