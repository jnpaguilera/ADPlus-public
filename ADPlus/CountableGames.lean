import ADPlus.SimultaneousPlays

/-!
# Games on a countable set of moves

`AD.on` is determinacy in functional form for games on a countable set `Y`. The strategies are
elements of `Y ^ finSeq Y`; they form an image of the reals, so `DC_ℝ` gives countable choice for
them (`DCReal.choose_on`).
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Interleaving -/

/-- The sequence whose odd entries are those of `p` and whose even entries are those of `q`. -/
noncomputable def mix (p q : M) : M := (p ↾ (odds : M)) ∪ (q ↾ (evens : M))

lemma kpair_mem_mix {p q i y : M} :
    ⟨i, y⟩ₖ ∈ mix p q ↔ (⟨i, y⟩ₖ ∈ p ∧ i ∈ (odds : M)) ∨ (⟨i, y⟩ₖ ∈ q ∧ i ∈ (evens : M)) := by
  simp [mix]

lemma evens_or_odds {i : M} (hi : i ∈ (ω : M)) : i ∈ (evens : M) ∨ i ∈ (odds : M) := by
  by_cases h : i ∈ (evens : M)
  exacts [.inl h, .inr (mem_odds_iff.2 ⟨hi, fun h' => h (mem_evens_iff.2 h')⟩)]

lemma not_evens_of_odds {i : M} (h : i ∈ (odds : M)) : i ∉ (evens : M) := fun h' =>
  (mem_odds_iff.1 h).2 (mem_evens_iff.1 h')

lemma mix_mem {Y p q : M} (hp : p ∈ Y ^ (ω : M)) (hq : q ∈ Y ^ (ω : M)) :
    mix p q ∈ Y ^ (ω : M) := by
  refine mem_function.intro (fun z hz => ?_) fun i hi => ?_
  · rcases mem_union_iff.1 hz with h | h
    · exact subset_prod_of_mem_function hp z (restrict_subset _ _ z h)
    · exact subset_prod_of_mem_function hq z (restrict_subset _ _ z h)
  · rcases evens_or_odds hi with h | h
    · refine ⟨q ‘ i, kpair_mem_mix.2 (.inr ⟨kpair_value_mem hq hi, h⟩), fun y hy => ?_⟩
      rcases kpair_mem_mix.1 hy with ⟨-, h'⟩ | ⟨h', -⟩
      exacts [absurd h (not_evens_of_odds h'), (value_eq hq h').symm]
    · refine ⟨p ‘ i, kpair_mem_mix.2 (.inl ⟨kpair_value_mem hp hi, h⟩), fun y hy => ?_⟩
      rcases kpair_mem_mix.1 hy with ⟨h', -⟩ | ⟨-, h'⟩
      exacts [(value_eq hp h').symm, absurd h' (not_evens_of_odds h)]

lemma mix_odd {Y p q i : M} (hp : p ∈ Y ^ (ω : M)) (hq : q ∈ Y ^ (ω : M)) (hi : i ∈ (ω : M))
    (h : i ∈ (odds : M)) : (mix p q) ‘ i = p ‘ i :=
  value_eq (mix_mem hp hq) (kpair_mem_mix.2 (.inl ⟨kpair_value_mem hp hi, h⟩))

lemma mix_even {Y p q i : M} (hp : p ∈ Y ^ (ω : M)) (hq : q ∈ Y ^ (ω : M)) (hi : i ∈ (ω : M))
    (h : i ∈ (evens : M)) : (mix p q) ‘ i = q ‘ i :=
  value_eq (mix_mem hp hq) (kpair_mem_mix.2 (.inr ⟨kpair_value_mem hq hi, h⟩))

lemma mix_kdefinable : KFun₂ (Set.univ : Set M) (mix : M → M → M) := by
  have h₁ := kelem_univ (odds : M); have h₂ := kelem_univ (evens : M)
  unfold mix; kdefinability

instance mix_definable : ℒₛₑₜ-function₂[M] mix := KDef.definable mix_kdefinable

/-- Plays have the same restriction to `n` if they agree below `n`. -/
lemma restrict_eq_of_agree {X p q n : M} (hp : p ∈ X ^ (ω : M)) (hq : q ∈ X ^ (ω : M))
    (hn : n ∈ (ω : M)) (h : ∀ i ∈ n, p ‘ i = q ‘ i) : p ↾ n = q ↾ n :=
  seq_ext (restrict_mem_function hp hn) (restrict_mem_function hq hn) fun i hi => by
    rw [value_restrict hp hn hi, value_restrict hq hn hi, h i hi]

lemma agree_of_restrict_eq {X p q n i : M} (hp : p ∈ X ^ (ω : M)) (hq : q ∈ X ^ (ω : M))
    (hn : n ∈ (ω : M)) (h : p ↾ n = q ↾ n) (hi : i ∈ n) : p ‘ i = q ‘ i := by
  rw [← value_restrict hp hn hi, h, value_restrict hq hn hi]

lemma mix_restrict_eq {Y p q p' q' n : M} (hp : p ∈ Y ^ (ω : M)) (hq : q ∈ Y ^ (ω : M))
    (hp' : p' ∈ Y ^ (ω : M)) (hq' : q' ∈ Y ^ (ω : M)) (hn : n ∈ (ω : M))
    (h₁ : ∀ i ∈ n, i ∈ (odds : M) → p ‘ i = p' ‘ i)
    (h₂ : ∀ i ∈ n, i ∈ (evens : M) → q ‘ i = q' ‘ i) :
    (mix p q) ↾ n = (mix p' q') ↾ n :=
  restrict_eq_of_agree (mix_mem hp hq) (mix_mem hp' hq') hn fun i hi => by
    have hiω := subset_omega_of_mem n hn i hi
    rcases evens_or_odds hiω with h | h
    · rw [mix_even hp hq hiω h, mix_even hp' hq' hiω h, h₂ i hi h]
    · rw [mix_odd hp hq hiω h, mix_odd hp' hq' hiω h, h₁ i hi h]

/-! ### Determinacy for a countable set of moves -/

lemma Enumerates.nonempty {e Y : M} (h : Enumerates e Y) : ∃ y, y ∈ Y :=
  ⟨_, value_mem h.1 zero_mem_ω⟩

lemma Enumerates.isEnum {e Y : M} (h : Enumerates e Y) : IsEnum e Y :=
  ⟨fun _ _ _ ha hb => (value_eq h.1 ha).symm.trans (value_eq h.1 hb), fun a ha => by
    obtain ⟨n, hn, rfl⟩ := h.2 a ha; exact ⟨n, hn, kpair_value_mem h.1 hn⟩⟩

lemma compose_restrict {X Z b g i : M} (hb : b ∈ X ^ (ω : M)) (hg : g ∈ Z ^ X) (hi : i ∈ (ω : M)) :
    compose (b ↾ i) g = (compose b g) ↾ i :=
  seq_ext (compose_function (restrict_mem_function hb hi) hg)
    (restrict_mem_function (compose_function hb hg) hi) fun k hk => by
      rw [value_compose (restrict_mem_function hb hi) hg hk, value_restrict hb hi hk,
        value_restrict (compose_function hb hg) hi hk,
        value_compose hb hg (subset_omega_of_mem i hi k hk)]

/-- The set of finite sequences from a countable set is countable. -/
lemma exists_isEnum_finSeq {Y : M} (hY : ∃ e : M, Enumerates e Y) :
    ∃ e : M, IsEnum e (finSeq Y) := by
  obtain ⟨e, he⟩ := hY
  obtain ⟨d, hd, hds⟩ := exists_enumeration (M := M)
  obtain ⟨g, hg⟩ := separation_exists ((ω : M) ×ˢ finSeq Y)
    (fun p => ∃ s, ⟨kpair.π₁ p, s⟩ₖ ∈ d ∧ kpair.π₂ p = compose s e) (by clear * -; definability)
  refine ⟨g, fun u a b ha hb => ?_, fun t ht => ?_⟩
  · obtain ⟨-, s, hs, h₁⟩ := (hg _).1 ha
    obtain ⟨-, s', hs', h₂⟩ := (hg _).1 hb
    simp only [kpair.π₁_kpair, kpair.π₂_kpair] at hs hs' h₁ h₂
    rw [h₁, h₂, hd _ _ _ hs hs']
  · obtain ⟨n, hn, htn⟩ := mem_finSeq_iff.1 ht
    obtain ⟨u, hu, hut⟩ := exists_indices he.1 (he.range_eq.symm ▸ htn)
    obtain ⟨m, hm, hmu⟩ := hds u (mem_finSeq_iff.2 ⟨n, hn, hu⟩)
    exact ⟨m, hm, (hg _).2 ⟨kpair_mem_iff.2 ⟨hm, ht⟩, u, by simpa using hmu, by simp [hut]⟩⟩

/-- **Determinacy in functional form for games on a countable set.** At stage `i` first the first
player plays `a(i)`, then the second player plays `b(i)`. -/
theorem AD.on (hM : M ⊨ ZF) (hAD : AD M) {Y : M} (hY : ∃ e, Enumerates e Y) (P : M → M → Prop)
    (hP : ℒₛₑₜ-relation P) :
    (∃ s ∈ Y ^ finSeq Y, ∀ a ∈ Y ^ (ω : M), ∀ b ∈ Y ^ (ω : M),
      (∀ i ∈ (ω : M), a ‘ i = s ‘ (b ↾ i)) → P a b) ∨
    ∃ t ∈ Y ^ finSeq Y, ∀ a ∈ Y ^ (ω : M), ∀ b ∈ Y ^ (ω : M),
      (∀ i ∈ (ω : M), b ‘ i = t ‘ (a ↾ (succ i))) → ¬ P a b := by
  obtain ⟨e, he⟩ := hY
  obtain ⟨g, hg, hge⟩ := exists_code_of_enum he.isEnum
  obtain ⟨c, hc, hci⟩ := exists_injection (M := M)
  -- a real `s` codes a strategy on `Y`
  have hcode : ∀ s ∈ (ω : M) ^ (ω : M), ∃ s' ∈ Y ^ finSeq Y, ∀ b ∈ Y ^ (ω : M), ∀ i ∈ (ω : M),
      s' ‘ (b ↾ i) = e ‘ (s ‘ (c ‘ ((compose b g) ↾ i))) := fun s hs => by
    obtain ⟨s', hs', hsv⟩ := exists_graph (X := finSeq Y) (Y := Y)
      (fun q => e ‘ (s ‘ (c ‘ (compose q g)))) (by clear * -; definability) fun q hq => by
        obtain ⟨n, hn, hq⟩ := mem_finSeq_iff.1 hq
        exact value_mem he.1 (value_mem hs (value_mem hc
          (mem_finSeq_iff.2 ⟨n, hn, compose_function hq hg⟩)))
    refine ⟨s', hs', fun b hb i hi => ?_⟩
    rw [value_eq hs' ((hsv _ _).2 ⟨restrict_mem_finSeq hb hi, rfl⟩), compose_restrict hb hg hi]
  have hback : ∀ b ∈ Y ^ (ω : M), compose (compose b g) e = b := fun b hb =>
    play_ext (compose_function (compose_function hb hg) he.1) hb fun i hi => by
      rw [value_compose (compose_function hb hg) he.1 hi, value_compose hb hg hi,
        hge _ (value_mem hb hi)]
  rcases hAD.functional hM hc hci (fun x y => P (compose x e) (compose y e))
    (by clear * - hP; definability) with ⟨s, hs, h⟩ | ⟨t, ht, h⟩
  · obtain ⟨s', hs', hv⟩ := hcode s hs
    refine .inl ⟨s', hs', fun a ha b hb hab => ?_⟩
    obtain ⟨h₁, h₂⟩ := h _ (compose_function hb hg)
    rw [hback b hb] at h₂
    have : compose (LI c s (compose b g)) e = a :=
      play_ext (compose_function h₁ he.1) ha fun i hi => by
        rw [value_compose h₁ he.1 hi, LI_digit h₁ hi, hab i hi, hv b hb i hi]
    rwa [this] at h₂
  · obtain ⟨t', ht', hv⟩ := hcode t ht
    refine .inr ⟨t', ht', fun a ha b hb hab => ?_⟩
    obtain ⟨h₁, h₂⟩ := h _ (compose_function ha hg)
    rw [hback a ha] at h₂
    have : compose (LII c t (compose a g)) e = b :=
      play_ext (compose_function h₁ he.1) hb fun i hi => by
        rw [value_compose h₁ he.1 hi, LII_digit h₁ hi, hab i hi, hv a ha _ (ω_succ_closed hi)]
    rwa [this] at h₂

/-! ### Choice of countably many strategies -/

/-- The set of functions from a countable set to a countable set is an image of the reals. -/
lemma isRealImage_functions {A Y : M} (hA : ∃ e : M, IsEnum e A) (hY : ∃ e : M, Enumerates e Y) :
    IsRealImage (Y ^ A) := by
  obtain ⟨d, hd⟩ := hA
  obtain ⟨c, hc, hcd⟩ := exists_code_of_enum hd
  obtain ⟨e, he⟩ := hY
  refine .of_rel (fun z f => f ∈ Y ^ A ∧ ∀ a ∈ A, f ‘ a = e ‘ (z ‘ (c ‘ a))) 
    (by clear * -; definability) (fun z _ f f' hf hf' => ?_) fun f hf => ?_
  · exact fun_ext_mem hf.1 hf'.1 fun a ha => by rw [hf.2 a ha, hf'.2 a ha]
  · have hid := identity_mem_function (ω : M)
    have hiv : ∀ n ∈ (ω : M), (identity (ω : M)) ‘ n = n := fun n hn =>
      value_eq hid (kpair_mem_identity_iff.2 ⟨hn, rfl⟩)
    obtain ⟨z, hz, hzv⟩ := exists_select (X := (ω : M)) (A := (ω : M)) hid
      (fun s hs t ht h => by rwa [hiv s hs, hiv t ht] at h)
      (fun n m => ∀ a ∈ A, c ‘ a = n → f ‘ a = e ‘ m) (by clear * -; definability) fun n _ => by
        by_cases h : ∃ a ∈ A, c ‘ a = n
        · obtain ⟨a, ha, rfl⟩ := h
          obtain ⟨m, hm, h'⟩ := he.2 _ (value_mem hf ha)
          refine ⟨m, hm, fun b hb hab => ?_⟩
          rw [h', ← hcd b hb, hab, hcd a ha]
        · exact ⟨0, zero_mem_ω, fun a ha h' => absurd ⟨a, ha, h'⟩ h⟩
    exact ⟨z, hz, hf, fun a ha => hzv _ (value_mem hc ha) a ha rfl⟩

lemma IsRealImage.of_enumerates {Y : M} (hY : ∃ e : M, Enumerates e Y) : IsRealImage Y := by
  obtain ⟨e, he⟩ := hY
  refine .of_rel (fun z y => y = e ‘ (z ‘ 0)) (by clear * -; definability)
    (fun _ _ _ _ h h' => h.trans h'.symm) fun y hy => ?_
  obtain ⟨n, hn, rfl⟩ := he.2 y hy
  obtain ⟨z, hz, hzr⟩ := exists_graph (X := (ω : M)) (Y := (ω : M)) (fun _ => n)
    (by clear * -; definability) fun _ _ => hn
  exact ⟨z, hz, by rw [value_eq hz ((hzr _ _).2 ⟨zero_mem_ω, rfl⟩)]⟩

/-- **Countable choice** for families of nonempty subsets of an image of the reals. -/
theorem DCReal.choose_on (h : DCReal M) {I X : M} (hI : ∃ e : M, IsEnum e I) (hX : IsRealImage X)
    (hne : ∃ x, x ∈ X) (Q : M → M → Prop) (hQ : ℒₛₑₜ-relation Q) (hex : ∀ i ∈ I, ∃ x ∈ X, Q i x) :
    ∃ f ∈ X ^ I, ∀ i ∈ I, Q i (f ‘ i) := by
  obtain ⟨e, he⟩ := hI
  obtain ⟨c, hc, hce⟩ := exists_code_of_enum he
  obtain ⟨g, hg, hgd, hgr⟩ := hX
  have hgv : ∀ x ∈ X, ∃ r ∈ (ω : M) ^ (ω : M), g ‘ r = x := fun x hx => by
    obtain ⟨r, hr⟩ := mem_range_iff.1 (hgr x hx)
    have := hg
    exact ⟨r, hgd r (mem_domain_of_kpair_mem hr), value_eq hg.mem_function hr⟩
  obtain ⟨F, hF, hFv⟩ := h.exists_seq (fun n r => r ∈ (ω : M) ^ (ω : M) ∧ g ‘ r ∈ X ∧
    (e ‘ n ∈ I → Q (e ‘ n) (g ‘ r))) (by clear * - hQ; definability) (fun n _ => by
      by_cases hn : e ‘ n ∈ I
      · obtain ⟨x, hx, hQx⟩ := hex _ hn
        obtain ⟨r, hr, rfl⟩ := hgv x hx
        exact ⟨r, hr, hx, fun _ => hQx⟩
      · obtain ⟨x, hx⟩ := hne
        obtain ⟨r, hr, rfl⟩ := hgv x hx
        exact ⟨r, hr, hx, fun h' => absurd h' hn⟩) fun _ _ h' => h'.1
  obtain ⟨f, hf, hfv⟩ := exists_graph (X := I) (Y := X) (fun i => g ‘ (F ‘ (c ‘ i)))
    (by clear * -; definability) fun i hi => (hFv _ (value_mem hc hi)).2.1
  refine ⟨f, hf, fun i hi => ?_⟩
  have := (hFv _ (value_mem hc hi)).2.2
  rw [hce i hi] at this
  rw [value_eq hf ((hfv _ _).2 ⟨hi, rfl⟩)]
  exact this hi

end ADPlus
