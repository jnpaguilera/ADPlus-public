import ADPlus.Sentences

/-!
# Sanity checks on the definitions

Theorems about an arbitrary model of ZF which test that the definitions in the main statement are
neither empty nor ambiguous: `ω` and the set of reals exist and are unique, evenness alternates,
the three kinds of label in an `∞`-Borel code are distinct, evaluation of a code at a real is
unambiguous, and basic sets are `∞`-Borel. Some of these facts are also used in the proof.
-/

open FirstOrder Language

universe u

namespace ADPlus

variable {M : Type u} [setLang.Structure M]

/-! ### The axioms in usable form -/

lemma ext (hM : M ⊨ ZF) {a b : M} (h : ∀ x, x ε a ↔ x ε b) : a = b :=
  realize_extensionalityAx.1 (hM.realize_of_mem _ .extensionality) a b h

lemma exists_upair (hM : M ⊨ ZF) (a b : M) : ∃ c, IsUPair c a b :=
  realize_pairingAx.1 (hM.realize_of_mem _ .pairing) a b

lemma exists_powerset (hM : M ⊨ ZF) (a : M) : ∃ b, ∀ x, x ε b ↔ Sub x a :=
  realize_powersetAx.1 (hM.realize_of_mem _ .powerset) a

/-- Separation for a formula whose last variable is the element being tested. -/
lemma sep (hM : M ⊨ ZF) {n : ℕ} (φ : Fml (n + 1)) (ps : Fin n → M) (a : M) :
    ∃ b, ∀ x, x ε b ↔ x ε a ∧ φ.Realize default (Fin.snoc ps x : Fin (n + 1) → M) := by
  let g : Empty ⊕ Fin (n + 1) → Fin n ⊕ Unit :=
    Sum.elim Empty.elim (Fin.lastCases (Sum.inr ()) Sum.inl)
  obtain ⟨b, hb⟩ := (realize_separationAx _).1
    (hM.realize_of_mem _ (.separation (φ.toFormula.relabel g))) ps a
  refine ⟨b, fun x => (hb x).trans (and_congr_right' ?_)⟩
  rw [Formula.realize_relabel, BoundedFormula.realize_toFormula]
  apply iff_of_eq
  congr 1
  · exact Subsingleton.elim _ _
  · funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [g]

lemma not_mem_cycle (hM : M ⊨ ZF) {a b : M} (h₁ : a ε b) (h₂ : b ε a) : False := by
  obtain ⟨c, hc⟩ := exists_upair hM a b
  obtain ⟨x, hx, hmin⟩ := realize_foundationAx.1 (hM.realize_of_mem _ .foundation) c
    ⟨a, (hc a).2 (.inl rfl)⟩
  rcases (hc x).1 hx with rfl | rfl
  · exact hmin b ((hc b).2 (.inr rfl)) h₂
  · exact hmin a ((hc a).2 (.inl rfl)) h₁

lemma not_mem_self (hM : M ⊨ ZF) (a : M) : ¬ a ε a := fun h => not_mem_cycle hM h h

lemma IsEmp.eq (hM : M ⊨ ZF) {a b : M} (ha : IsEmp a) (hb : IsEmp b) : a = b :=
  ext hM fun x => iff_of_false (ha x) (hb x)

lemma IsSucc.eq (hM : M ⊨ ZF) {s t k : M} (hs : IsSucc s k) (ht : IsSucc t k) : s = t :=
  ext hM fun x => (hs x).trans (ht x).symm

lemma IsSucc.inj (hM : M ⊨ ZF) {s k l : M} (hk : IsSucc s k) (hl : IsSucc s l) : k = l := by
  rcases (hl k).1 ((hk k).2 (.inr rfl)) with h | h
  · rcases (hk l).1 ((hl l).2 (.inr rfl)) with h' | h'
    · exact (not_mem_cycle hM h h').elim
    · exact h'.symm
  · exact h

lemma IsUPair.eq (hM : M ⊨ ZF) {s t a b : M} (hs : IsUPair s a b) (ht : IsUPair t a b) : s = t :=
  ext hM fun x => (hs x).trans (ht x).symm

/-! ### `ω` and the reals -/

/-- `ω` exists in every model of ZF. -/
theorem exists_omega (hM : M ⊨ ZF) : ∃ w : M, IsOmega w := by
  obtain ⟨i, ⟨e, hei, he⟩, hi⟩ := realize_infinityAx.1 (hM.realize_of_mem _ .infinity)
  obtain ⟨w, hw⟩ := sep hM (n := 0) (fAll fun z => fIsInductive z ⟹ fMem 0 z) default i
  have hw' : ∀ x, x ε w ↔ x ε i ∧ ∀ z, IsInductive z → x ε z := fun x =>
    (hw x).trans (and_congr_right' (by simp; rfl))
  refine ⟨w, ⟨⟨e, he, (hw' e).2 ⟨hei, ?_⟩⟩, ?_⟩, fun v hv x hx => ((hw' x).1 hx).2 v hv⟩
  · rintro z ⟨⟨e', he', hz⟩, -⟩
    rwa [IsEmp.eq hM he he']
  · intro k hk
    obtain ⟨hki, hkz⟩ := (hw' k).1 hk
    obtain ⟨s, hsi, hs⟩ := hi k hki
    refine ⟨s, hs, (hw' s).2 ⟨hsi, fun z hz => ?_⟩⟩
    obtain ⟨t, ht, htz⟩ := hz.2 k (hkz z hz)
    rwa [IsSucc.eq hM hs ht]

/-- `ω` is unique. -/
theorem IsOmega.eq (hM : M ⊨ ZF) {w w' : M} (h : IsOmega w) (h' : IsOmega w') : w = w' :=
  ext hM fun x => ⟨h.2 w' h'.1 x, h'.2 w h.1 x⟩

/-- The set of reals exists in every model of ZF. -/
theorem exists_reals (hM : M ⊨ ZF) : ∃ R : M, IsReals R := by
  obtain ⟨w, hw⟩ := exists_omega hM
  obtain ⟨P, hP⟩ := exists_powerset hM w
  obtain ⟨Q, hQ⟩ := exists_powerset hM P
  obtain ⟨S, hS⟩ := exists_powerset hM Q
  obtain ⟨R, hR⟩ := sep hM (n := 1) (fIsFunc 1 0 0) ![w] S
  have hR' : ∀ x, x ε R ↔ x ε S ∧ IsFunc x w w := fun x =>
    (hR x).trans (and_congr_right' ((realize_fIsFunc _ _ _ _ _).trans Iff.rfl))
  refine ⟨R, w, hw, fun x => (hR' x).trans (and_iff_right_of_imp fun hx => (hS x).2 ?_)⟩
  intro p hp
  obtain ⟨a, b, ha, hb, s, t, hs, ht, hst⟩ := hx.1 p hp
  refine (hQ p).2 fun y hy => (hP y).2 fun z hz => ?_
  rcases (hst y).1 hy with rfl | rfl
  · rcases (hs z).1 hz with rfl | rfl <;> exact ha
  · rcases (ht z).1 hz with rfl | rfl
    · exact ha
    · exact hb

/-- The set of reals is unique. -/
theorem IsReals.eq (hM : M ⊨ ZF) {R R' : M} (h : IsReals R) (h' : IsReals R') : R = R' := by
  obtain ⟨w, hw, hR⟩ := h
  obtain ⟨w', hw', hR'⟩ := h'
  obtain rfl := hw.eq hM hw'
  exact ext hM fun x => (hR x).trans (hR' x).symm

/-! ### Induction and parity -/

/-- Induction on `ω`, for properties given by a formula with parameters. -/
theorem omega_induction (hM : M ⊨ ZF) {w : M} (hw : IsOmega w) {n : ℕ} (φ : Fml (n + 1))
    (ps : Fin n → M) (P : M → Prop)
    (hP : ∀ x, φ.Realize default (Fin.snoc ps x : Fin (n + 1) → M) ↔ P x)
    (zero : ∀ e, IsEmp e → P e) (succ : ∀ k s, k ε w → IsSucc s k → P k → P s) :
    ∀ k, k ε w → P k := by
  obtain ⟨d, hd⟩ := sep hM φ ps w
  simp only [hP] at hd
  refine fun k hk => ((hd k).1 (hw.2 d ⟨?_, ?_⟩ k hk)).2
  · obtain ⟨e, he, hew⟩ := hw.1.1
    exact ⟨e, he, (hd e).2 ⟨hew, zero e he⟩⟩
  · intro k hk
    obtain ⟨hkw, hPk⟩ := (hd k).1 hk
    obtain ⟨s, hs, hsw⟩ := hw.1.2 k hkw
    exact ⟨s, hs, (hd s).2 ⟨hsw, succ k s hkw hs hPk⟩⟩

lemma isTrans_of_mem_omega (hM : M ⊨ ZF) {w : M} (hw : IsOmega w) : ∀ k, k ε w → IsTrans k := by
  refine omega_induction hM hw (n := 0) (fIsTrans 0) default _
    (fun x => (realize_fIsTrans _ _ _).trans Iff.rfl) (fun e he x hx => (he x hx).elim) ?_
  intro k s _ hs hk x hx y hy
  rcases (hs x).1 hx with h | rfl
  · exact (hs y).2 (.inl (hk x h y hy))
  · exact (hs y).2 (.inl hy)

/-- `e` contains `0` and exactly one of `k`, `k + 1` for each `k < m`. -/
private def Alternates (e m : M) : Prop :=
  (∃ z, IsEmp z ∧ z ε e) ∧ ∀ k s, k ε m → IsSucc s k → (s ε e ↔ ¬ k ε e)

private def fAlternates {n : ℕ} (e m : Fin n) : Fml n :=
  (fEx fun z => fIsEmp z ⊓ fMem z e⁺) ⊓
    fAll fun k => fAll fun s => fMem k⁺ m⁺⁺ ⟹ (fIsSucc s k⁺ ⟹ (fMem s e⁺⁺ ⇔ ∼(fMem k⁺ e⁺⁺)))

private lemma realize_fAlternates {n : ℕ} (v : Empty → M) (xs : Fin n → M) (e m : Fin n) :
    (fAlternates e m).Realize v xs ↔ Alternates (xs e) (xs m) := by
  simp [fAlternates, Alternates]

private lemma exists_alternates (hM : M ⊨ ZF) {w : M} (hw : IsOmega w) :
    ∀ m, m ε w → ∃ e, Alternates e m := by
  refine omega_induction hM hw (n := 0) (fEx fun e => fAlternates e 0) default _
    (fun x => (realize_fEx _ _ _).trans (exists_congr fun e => realize_fAlternates _ _ _ _)) ?_ ?_
  · intro z hz
    obtain ⟨e, he⟩ := exists_upair hM z z
    exact ⟨e, ⟨z, hz, (he z).2 (.inl rfl)⟩, fun k _ hk => (hz k hk).elim⟩
  · rintro m s hm hs ⟨e, ⟨z, hz, hze⟩, he⟩
    have hsw : s ε w := by
      obtain ⟨t, ht, htw⟩ := hw.1.2 m hm
      rwa [IsSucc.eq hM hs ht]
    have hms : m ε s := (hs m).2 (.inr rfl)
    have hsm : ¬ s ε m := fun h => not_mem_cycle hM h hms
    -- `d` agrees with `e` except possibly at `s`, where it is corrected
    obtain ⟨d, hd⟩ := sep hM (n := 3)
      ((fMem 3 0 ⊓ ∼(fEq 3 1)) ⊔ (fEq 3 1 ⊓ ∼(fMem 2 0))) ![e, s, m] w
    have hd' : ∀ x, x ε d ↔ x ε w ∧ ((x ε e ∧ x ≠ s) ∨ (x = s ∧ ¬ m ε e)) := fun x =>
      (hd x).trans (and_congr_right' (by simp))
    have hdw : ∀ x, x ε w → x ≠ s → (x ε d ↔ x ε e) := fun x hx hxs => by simp [hd', hx, hxs]
    have hds : s ε d ↔ ¬ m ε e := by simp [hd', hsw]
    have hms' : m ≠ s := fun h => not_mem_self hM s (h ▸ hms)
    refine ⟨d, ⟨z, hz, ?_⟩, fun k t hk ht => ?_⟩
    · obtain ⟨z', hz', hzw⟩ := hw.1.1
      obtain rfl := hz.eq hM hz'
      exact (hdw z hzw fun h => hz m (h ▸ hms)).2 hze
    · have htw' : t ε w ∧ k ε w := by
        have hkw : k ε w := by
          rcases (hs k).1 hk with h | rfl
          · have : ∀ m, m ε w → ∀ k, k ε m → k ε w := by
              refine omega_induction hM hw (n := 1) (fSub 1 0) ![w] (fun m => ∀ k, k ε m → k ε w)
                (fun x => (realize_fSub _ _ _ _).trans Iff.rfl) (fun e he x hx => (he x hx).elim) ?_
              intro k s hk hs ih x hx
              rcases (hs x).1 hx with h | rfl
              · exact ih x h
              · exact hk
            exact this m hm k h
          · exact hm
        obtain ⟨t', ht', htw⟩ := hw.1.2 k hkw
        exact ⟨by rwa [IsSucc.eq hM ht ht'], hkw⟩
      rcases (hs k).1 hk with h | rfl
      · have hts : t ≠ s := by
          rintro rfl
          obtain rfl := ht.inj hM hs
          exact not_mem_self hM _ h
        have hks : k ≠ s := by rintro rfl; exact hsm h
        rw [hdw t htw'.1 hts, hdw k htw'.2 hks]
        exact he k t h ht
      · obtain rfl := IsSucc.eq hM ht hs
        rw [hds, hdw k hm hms']

private lemma alternates_agree (hM : M ⊨ ZF) {w m e e' : M} (hw : IsOmega w) (hm : m ε w)
    (he : Alternates e m) (he' : Alternates e' m) : m ε e ↔ m ε e' := by
  have key : ∀ k, k ε w → (k ε m ∨ k = m) → (k ε e ↔ k ε e') := by
    refine omega_induction hM hw (n := 3)
      ((fMem 3 0 ⊔ fEq 3 0) ⟹ (fMem 3 1 ⇔ fMem 3 2)) ![m, e, e'] _
      (fun x => by simp only [BoundedFormula.realize_imp, BoundedFormula.realize_sup,
        BoundedFormula.realize_iff, realize_fMem, realize_fEq]; exact Iff.rfl) ?_ ?_
    · intro z hz _
      obtain ⟨⟨a, ha, hae⟩, -⟩ := he
      obtain ⟨⟨b, hb, hbe⟩, -⟩ := he'
      exact iff_of_true (hz.eq hM ha ▸ hae) (hz.eq hM hb ▸ hbe)
    · intro k s _ hs ih hsm
      have hk : k ε m := by
        rcases hsm with h | rfl
        · exact isTrans_of_mem_omega hM hw m hm s h k ((hs k).2 (.inr rfl))
        · exact (hs k).2 (.inr rfl)
      rw [he.2 k s hk hs, he'.2 k s hk hs, ih (.inl hk)]
  exact key m hm (.inr rfl)

private lemma isEvenNat_iff (hM : M ⊨ ZF) {w m e : M} (hw : IsOmega w) (hm : m ε w)
    (he : Alternates e m) : IsEvenNat m ↔ m ε e := by
  constructor
  · rintro ⟨w', e', z, -, -, hz, hze, hme, h⟩
    exact (alternates_agree hM hw hm ⟨⟨z, hz, hze⟩, h⟩ he).1 hme
  · intro hme
    obtain ⟨⟨z, hz, hze⟩, h⟩ := he
    exact ⟨w, e, z, hw, hm, hz, hze, hme, h⟩

/-- Zero is even, so player I moves first. -/
theorem isEvenNat_zero (hM : M ⊨ ZF) {z : M} (hz : IsEmp z) : IsEvenNat z := by
  obtain ⟨w, hw⟩ := exists_omega hM
  obtain ⟨z', hz', hzw⟩ := hw.1.1
  obtain rfl := hz.eq hM hz'
  obtain ⟨e, he⟩ := exists_upair hM z z
  exact ⟨w, e, z, hw, hzw, hz, (he z).2 (.inl rfl), (he z).2 (.inl rfl),
    fun k _ hk => (hz k hk).elim⟩

/-- Evenness alternates, so the players move in turn. -/
theorem isEvenNat_succ (hM : M ⊨ ZF) {w m s : M} (hw : IsOmega w) (hm : m ε w)
    (hs : IsSucc s m) : IsEvenNat s ↔ ¬ IsEvenNat m := by
  have hsw : s ε w := by
    obtain ⟨t, ht, htw⟩ := hw.1.2 m hm
    rwa [IsSucc.eq hM hs ht]
  obtain ⟨e, he⟩ := exists_alternates hM hw s hsw
  have hem : Alternates e m := ⟨he.1, fun k t hk ht => he.2 k t ((hs k).2 (.inl hk)) ht⟩
  rw [isEvenNat_iff hM hw hsw he, isEvenNat_iff hM hw hm hem]
  exact he.2 m s ((hs m).2 (.inr rfl)) hs

/-! ### Codes for `∞`-Borel sets -/

lemma not_isNegLabel_of_isBasicLabel {l n m : M} (h : IsBasicLabel l n m) : ¬ IsNegLabel l := by
  obtain ⟨_, -, -, -, s, t, -, -, hl⟩ := h
  exact fun he => he s ((hl s).2 (.inl rfl))

lemma not_isNegLabel_of_isUnionLabel {l : M} (h : IsUnionLabel l) : ¬ IsNegLabel l := by
  obtain ⟨z, -, hl⟩ := h
  exact fun he => he z ((hl z).2 (.inr rfl))

lemma not_isUnionLabel_of_isBasicLabel {l n m : M} (h : IsBasicLabel l n m) :
    ¬ IsUnionLabel l := by
  obtain ⟨_, -, -, -, s, t, hs, -, hl⟩ := h
  rintro ⟨z, hz, hz'⟩
  rcases (hz' s).1 ((hl s).2 (.inl rfl)) with h | rfl
  · exact hz s h
  · exact hz n ((hs n).2 (.inl rfl))

/-- The components of an ordered pair are determined by the pair. -/
lemma IsOPair.inj (hM : M ⊨ ZF) {p a b a' b' : M} (h : IsOPair p a b) (h' : IsOPair p a' b') :
    a = a' ∧ b = b' := by
  obtain ⟨s, t, hs, ht, hp⟩ := h
  obtain ⟨s', t', hs', ht', hp'⟩ := h'
  have haa : a = a' := by
    rcases (hp s').1 ((hp' s').2 (.inl rfl)) with rfl | rfl
    · simpa using (hs' a).1 ((hs a).2 (.inl rfl))
    · simpa using (hs' a).1 ((ht a).2 (.inl rfl))
  subst haa
  obtain rfl := hs.eq hM hs'
  refine ⟨rfl, ?_⟩
  have h₁ : b = a ∨ b = b' := by
    rcases (hp' t).1 ((hp t).2 (.inr rfl)) with rfl | rfl
    · exact .inl (by simpa using (hs b).1 ((ht b).2 (.inr rfl)))
    · exact (ht' b).1 ((ht b).2 (.inr rfl))
  have h₂ : b' = a ∨ b' = b := by
    rcases (hp t').1 ((hp' t').2 (.inr rfl)) with rfl | rfl
    · exact .inl (by simpa using (hs b').1 ((ht' b').2 (.inr rfl)))
    · exact (ht b').1 ((ht' b').2 (.inr rfl))
  rcases h₁ with rfl | h
  · rcases h₂ with h | h <;> exact h.symm
  · exact h

/-- A Boolean tree has at most one truth set at a given real, so `CodeTrue` is unambiguous. -/
theorem IsTruthSet.eq (hM : M ⊨ ZF) {T l x E E' : M} (hT : IsBoolTree T l)
    (h : IsTruthSet T l x E) (h' : IsTruthSet T l x E') : E = E' := by
  obtain ⟨hord, hwf, ⟨Y, hl⟩, hnode⟩ := hT
  obtain ⟨D, hD⟩ := sep hM (n := 2) (∼(fMem 2 0 ⇔ fMem 2 1)) ![E, E'] T
  have hD' : ∀ s, s ε D ↔ s ε T ∧ ¬ (s ε E ↔ s ε E') := fun s =>
    (hD s).trans (and_congr_right' (by
      simp only [BoundedFormula.realize_not, BoundedFormula.realize_iff, realize_fMem]
      exact Iff.rfl))
  have hempty : ∀ s, ¬ s ε D := by
    by_contra hne
    push Not at hne
    obtain ⟨s, hsD, hmin⟩ := hwf D (fun s hs => ((hD' s).1 hs).1) hne
    obtain ⟨hsT, hs⟩ := (hD' s).1 hsD
    -- the two sets agree on the immediate successors of `s`
    have hch : ∀ t, IsChild T s t → (t ε E ↔ t ε E') := by
      rintro t ⟨htT, n, n', hsn, hn', htn', hr⟩
      by_contra hcon
      have hst : Sub s t := fun q hq => ((hr q).1 hq).1
      obtain rfl := hmin t ((hD' t).2 ⟨htT, hcon⟩) hst
      obtain ⟨Y₁, h₁⟩ := hsn
      obtain ⟨Y₂, h₂⟩ := htn'
      obtain ⟨y, ⟨p, hp, hpt⟩, -⟩ := h₂.2 n ((hn' n).2 (.inr rfl))
      obtain ⟨a, b, ha, -, hab⟩ := h₁.1 p hpt
      obtain ⟨rfl, -⟩ := hp.inj hM hab
      exact not_mem_self hM _ ha
    obtain ⟨a, ha, -⟩ := hl.2 s hsT
    obtain ⟨b₁, b₂, b₃⟩ := h.2 s a hsT ha
    obtain ⟨c₁, c₂, c₃⟩ := h'.2 s a hsT ha
    apply hs
    rcases hnode s a hsT ha with ⟨⟨n, m, hb⟩, -⟩ | ⟨hneg, -⟩ | hun
    · rw [b₁ n m hb, c₁ n m hb]
    · rw [b₂ hneg, c₂ hneg]
      exact exists_congr fun t => and_congr_right fun ht => not_congr (hch t ht)
    · rw [b₃ hun, c₃ hun]
      exact exists_congr fun t => and_congr_right fun ht => hch t ht
  refine ext hM fun s => ⟨fun hs => ?_, fun hs => ?_⟩
  · by_contra hc
    exact hempty s ((hD' s).2 ⟨h.1 s hs, fun hi => hc (hi.1 hs)⟩)
  · by_contra hc
    exact hempty s ((hD' s).2 ⟨h'.1 s hs, fun hi => hc (hi.2 hs)⟩)

/-- Ordered pairs exist. -/
lemma exists_opair (hM : M ⊨ ZF) (a b : M) : ∃ p, IsOPair p a b := by
  obtain ⟨s, hs⟩ := exists_upair hM a a
  obtain ⟨t, ht⟩ := exists_upair hM a b
  obtain ⟨p, hp⟩ := exists_upair hM s t
  exact ⟨p, s, t, hs, ht, hp⟩

/-- Basic sets are `∞`-Borel, by a tree with a single node. In particular codes exist. -/
theorem IsBasic.isInfBorel (hM : M ⊨ ZF) {R B : M} (hB : IsBasic R B) : IsInfBorel R B := by
  obtain ⟨w, n, m, hw, hn, hm, hB⟩ := hB
  obtain ⟨z, hz, hzw⟩ := hw.1.1
  obtain ⟨T, hT⟩ := exists_upair hM z z
  obtain ⟨a, ha⟩ := exists_opair hM n m
  obtain ⟨q, hq⟩ := exists_opair hM z a
  obtain ⟨l, hl⟩ := exists_upair hM q q
  obtain ⟨Y, hY⟩ := exists_upair hM a a
  obtain ⟨c, hc⟩ := exists_opair hM T l
  have hT' : ∀ s, s ε T ↔ s = z := fun s => (hT s).trans or_self_iff
  have hl' : ∀ s, s ε l ↔ s = q := fun s => (hl s).trans or_self_iff
  have happ : ∀ s b, App l s b → s = z ∧ b = a := by
    rintro s b ⟨p, hp, hpl⟩
    obtain rfl := (hl' p).1 hpl
    exact hp.inj hM hq
  have hbasic : IsBasicLabel a n m := ⟨w, hw, hn, hm, ha⟩
  have hdom : ∀ k, HasDom z k → IsEmp k := by
    rintro k ⟨Y', hk⟩ i hi
    obtain ⟨y, ⟨p, -, hp⟩, -⟩ := hk.2 i hi
    exact hz p hp
  have htree : IsBoolTree T l := by
    refine ⟨⟨⟨z, w, ⟨fun x hx => (hz x hx).elim, fun x hx => (hz x hx).elim⟩, hw, ?_⟩,
      ⟨z, (hT' z).2 rfl⟩, ?_⟩, ?_, ⟨Y, ?_, ?_⟩, ?_⟩
    · intro s hs
      obtain rfl := (hT' s).1 hs
      exact ⟨s, hzw, fun p hp => (hz p hp).elim, fun x hx => (hz x hx).elim⟩
    · intro s k i r hs hk hi hr
      obtain rfl := (hT' s).1 hs
      exact (hdom k hk i hi).elim
    · rintro D hD ⟨s, hs⟩
      exact ⟨s, hs, fun t ht _ => ((hT' t).1 (hD t ht)).trans ((hT' s).1 (hD s hs)).symm⟩
    · intro p hp
      obtain rfl := (hl' p).1 hp
      exact ⟨z, a, (hT' z).2 rfl, (hY a).2 (.inl rfl), hq⟩
    · intro x hx
      obtain rfl := (hT' x).1 hx
      exact ⟨a, ⟨q, hq, (hl' q).2 rfl⟩, fun b hb => (happ _ b hb).2⟩
    · intro s b hs hb
      obtain ⟨rfl, rfl⟩ := happ s b hb
      refine .inl ⟨⟨n, m, hbasic⟩, ?_⟩
      rintro t ⟨ht, k, k', -, hk, ht', -⟩
      obtain rfl := (hT' t).1 ht
      exact hdom k' ht' k ((hk k).2 (.inr rfl))
  refine ⟨c, ⟨T, l, hc, htree⟩, fun x => (hB x).trans (and_congr_right fun _ => ?_)⟩
  constructor
  · intro hx
    refine ⟨T, l, T, z, hc, ⟨fun _ h => h, fun s b hs hb => ?_⟩, hz, (hT' z).2 rfl⟩
    obtain ⟨rfl, rfl⟩ := happ s b hb
    refine ⟨fun n' m' h' => ?_, fun h => (not_isNegLabel_of_isBasicLabel hbasic h).elim,
      fun h => (not_isUnionLabel_of_isBasicLabel hbasic h).elim⟩
    obtain ⟨_, -, -, -, h'⟩ := h'
    obtain ⟨rfl, rfl⟩ := h'.inj hM ha
    exact iff_of_true hs hx
  · rintro ⟨T', l', E, z', hc', hE, hz', hzE⟩
    obtain ⟨rfl, rfl⟩ := hc'.inj hM hc
    obtain rfl := IsEmp.eq hM hz hz'
    exact ((hE.2 z a ((hT' z).2 rfl) ⟨q, hq, (hl' q).2 rfl⟩).1 n m hbasic).1 hzE

end ADPlus
