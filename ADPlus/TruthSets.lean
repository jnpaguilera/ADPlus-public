import ADPlus.Rank

/-!
# Truth sets of Boolean trees

`exists_truthSet`: in every model of ZF, every Boolean tree has a truth set at every real `x`, that
is, a set consisting of exactly the nodes that are true at `x`. By `IsTruthSet.eq` it is unique. So
the definition of `CodeTrue` is meaningful for all codes.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

lemma hasDom_iff {s n : M} : HasDom s n ↔ IsFunction s ∧ domain s = n := by
  simp only [HasDom, isFunc_iff]
  constructor
  · rintro ⟨Y, h⟩; exact ⟨IsFunction.of_mem h, domain_eq_of_mem_function h⟩
  · rintro ⟨h, rfl⟩; exact ⟨_, h.mem_function⟩

lemma isChild_iff {T s t : M} : IsChild T s t ↔ t ∈ T ∧ IsFunction s ∧ IsFunction t ∧
    domain t = succ (domain s) ∧ s = t ↾ (domain s) := by
  simp only [IsChild, hasDom_iff, isSucc_iff, isRestr_iff, mem_iff_mem]
  constructor
  · rintro ⟨h, n, n', ⟨h₁, rfl⟩, rfl, ⟨h₂, h₃⟩, h₄⟩; exact ⟨h, h₁, h₂, h₃, h₄⟩
  · rintro ⟨h, h₁, h₂, h₃, h₄⟩; exact ⟨h, _, _, ⟨h₁, rfl⟩, rfl, ⟨h₂, h₃⟩, h₄⟩

instance isChild_definable : ℒₛₑₜ-relation₃[M] IsChild := by
  have : ℒₛₑₜ-relation₃[M] (fun T s t => t ∈ T ∧ IsFunction s ∧ IsFunction t ∧
    domain t = succ (domain s) ∧ s = t ↾ (domain s)) := by definability
  exact this.of_iff fun v => isChild_iff

instance app_definable : ℒₛₑₜ-relation₃[M] App := by
  have : ℒₛₑₜ-relation₃[M] (fun f x y => ⟨x, y⟩ₖ ∈ f) := by definability
  exact this.of_iff fun v => app_iff

lemma isBasicLabel_iff {l n m : M} :
    IsBasicLabel l n m ↔ n ∈ (ω : M) ∧ m ∈ (ω : M) ∧ l = ⟨n, m⟩ₖ := by
  simp [IsBasicLabel, isOmega_iff, isOPair_iff, mem_iff_mem]
instance isBasicLabel_definable : ℒₛₑₜ-relation₃[M] IsBasicLabel := by
  have : ℒₛₑₜ-relation₃[M] (fun l n m => n ∈ (ω : M) ∧ m ∈ (ω : M) ∧ l = ⟨n, m⟩ₖ) := by definability
  exact this.of_iff fun v => isBasicLabel_iff
lemma isUnionLabel_iff {l : M} : IsUnionLabel l ↔ l = succ ∅ := by
  simp [IsUnionLabel, isEmp_iff, isSucc_iff]

/-- truth at the node `s`, computed from the truth values `w` at the successors -/
def NodeTrue (T l x w s : M) : Prop :=
  (∃ n m, App l s ⟨n, m⟩ₖ ∧ n ∈ (ω : M) ∧ m ∈ (ω : M) ∧ App x n m) ∨
  (App l s ∅ ∧ ∃ t, IsChild T s t ∧ t ∉ w) ∨ (App l s (succ ∅) ∧ ∃ t, IsChild T s t ∧ t ∈ w)

lemma nodeTrue_definable (T l x : M) : ℒₛₑₜ-relation (fun w s => NodeTrue T l x w s) := by
  unfold NodeTrue
  refine .or ?_ (.or ?_ ?_) <;> definability

theorem exists_truthSet_of_rank {T l ρ : M} (hT : IsBoolTree T l) (x : M)
    (hρo : ∀ s ∈ T, IsOrdinal (ρ ‘ s))
    (hρ : ∀ s ∈ T, ∀ t, IsChild T s t → ρ ‘ t ∈ ρ ‘ s) : ∃ E, IsTruthSet T l x E := by
  obtain ⟨-, -, ⟨Y, hl⟩, -⟩ := hT
  have hN := nodeTrue_definable T l x
  let F : M → M := fun f => {s ∈ T ; ρ ‘ s ∈ domain f ∧ ∃ w, ⟨ρ ‘ s, w⟩ₖ ∈ f ∧ NodeTrue T l x w s}
  have hF : ∀ f s, s ∈ F f ↔ s ∈ T ∧ ∃ w, ⟨ρ ‘ s, w⟩ₖ ∈ f ∧ NodeTrue T l x w s := fun f s => by
    simp only [F, mem_sep_iff]
    exact and_congr_right fun _ => ⟨fun h => h.2,
      fun ⟨w, h, h'⟩ => ⟨mem_domain_of_kpair_mem h, w, h, h'⟩⟩
  have hFd : ℒₛₑₜ-function₁ F := by
    have : ℒₛₑₜ-relation (fun a f : M => ∀ s, s ∈ a ↔
      s ∈ T ∧ ∃ w, ⟨ρ ‘ s, w⟩ₖ ∈ f ∧ NodeTrue T l x w s) := by clear * - hN; definability
    refine this.of_iff fun v => ?_
    simp only [mem_ext_iff (x := v 0), hF]
    exact Iff.rfl
  let W : M → M := Replacement.transfiniteRec F hFd
  have hWd : ℒₛₑₜ-function₁ W := Replacement.transfiniteRec_definable _
  have hW : ∀ α : M, IsOrdinal α → ∀ s, s ∈ W α ↔
      s ∈ T ∧ ρ ‘ s ∈ α ∧ NodeTrue T l x (W (ρ ‘ s)) s := by
    intro α hα s
    rw [show W α = _ from Replacement.transfiniteRec_spec _ _ (IsOrdinal.toOrdinal α), hF]
    refine and_congr_right fun _ => ?_
    simp only [repl_spec, kpair_iff]
    constructor
    · rintro ⟨w, ⟨β', hβ', rfl, rfl⟩, h⟩; exact ⟨hβ', h⟩
    · rintro ⟨hβ, h⟩; exact ⟨_, ⟨_, hβ, rfl, rfl⟩, h⟩
  obtain ⟨E, hE⟩ := separation_exists T (fun s => NodeTrue T l x (W (ρ ‘ s)) s)
    (by clear * - hN hWd; definability)
  have hch : ∀ s ∈ T, ∀ t, IsChild T s t → (t ∈ W (ρ ‘ s) ↔ t ∈ E) := fun s hs t ht => by
    rw [hW _ (hρo s hs), hE]
    exact and_congr_right fun _ => and_iff_right (hρ s hs t ht)
  have : IsFunction l := IsFunction.of_mem (isFunc_iff.1 hl)
  refine ⟨E, fun s hs => ((hE s).1 hs).1, fun s a hs ha => ?_⟩
  have ha' := app_iff.1 ha
  have huniq : ∀ b, App l s b → b = a := fun b hb => IsFunction.unique (app_iff.1 hb) ha'
  have hsE : s ∈ E ↔ NodeTrue T l x (W (ρ ‘ s)) s := (hE s).trans (and_iff_right hs)
  refine ⟨fun n m hb => ?_, fun hneg => ?_, fun hun => ?_⟩
  · have hb' := isBasicLabel_iff.1 hb
    rw [mem_iff_mem, hsE]
    constructor
    · rintro (⟨n', m', h, -, -, h'⟩ | ⟨h, -⟩ | ⟨h, -⟩)
      · obtain ⟨rfl, rfl⟩ := kpair_iff.1 ((huniq _ h).trans hb'.2.2)
        exact h'
      · exact absurd (isEmp_iff.2 (huniq _ h).symm) (not_isNegLabel_of_isBasicLabel hb)
      · exact absurd (isUnionLabel_iff.2 (huniq _ h).symm) (not_isUnionLabel_of_isBasicLabel hb)
    · intro h
      exact .inl ⟨n, m, hb'.2.2 ▸ ha, hb'.1, hb'.2.1, h⟩
  · rw [mem_iff_mem, hsE]
    constructor
    · rintro (⟨n', m', h, h₁, h₂, -⟩ | ⟨-, t, ht, h⟩ | ⟨h, -⟩)
      · exact absurd hneg (not_isNegLabel_of_isBasicLabel
          (isBasicLabel_iff.2 ⟨h₁, h₂, (huniq _ h).symm⟩))
      · exact ⟨t, ht, fun h' => h ((hch s hs t ht).2 h')⟩
      · exact absurd hneg (not_isNegLabel_of_isUnionLabel (isUnionLabel_iff.2 (huniq _ h).symm))
    · rintro ⟨t, ht, h⟩
      exact .inr (.inl ⟨(isEmp_iff.1 hneg : a = ∅) ▸ ha, t, ht, fun h' => h ((hch s hs t ht).1 h')⟩)
  · rw [mem_iff_mem, hsE]
    constructor
    · rintro (⟨n', m', h, h₁, h₂, -⟩ | ⟨h, -⟩ | ⟨-, t, ht, h⟩)
      · exact absurd hun (not_isUnionLabel_of_isBasicLabel
          (isBasicLabel_iff.2 ⟨h₁, h₂, (huniq _ h).symm⟩))
      · exact absurd (isEmp_iff.2 (huniq _ h).symm) (not_isNegLabel_of_isUnionLabel hun)
      · exact ⟨t, ht, (hch s hs t ht).1 h⟩
    · rintro ⟨t, ht, h⟩
      exact .inr (.inr ⟨isUnionLabel_iff.1 hun ▸ ha, t, ht, (hch s hs t ht).2 h⟩)

/-- the relation "`t` is a successor of `s`" is wellfounded, in the form needed for `exists_rank` -/
lemma child_wf {T : M} (hwf : IsWFTree T) {S : M} (hS : S ⊆ T) (hne : ∃ s, s ∈ S) :
    ∃ s ∈ S, ∀ t ∈ S, ¬ IsChild T s t := by
  obtain ⟨s, hs, h⟩ := hwf S hS hne
  refine ⟨s, hs, fun t ht hc => ?_⟩
  obtain ⟨-, -, -, h₂, h₃⟩ := isChild_iff.1 hc
  have hts : t = s := h t ht fun p (hp : p ∈ s) => by
    rw [h₃] at hp; exact restrict_subset _ _ _ hp
  rw [hts] at h₂
  exact ne_succ _ h₂

/-- **Truth sets exist**: for every Boolean tree and every real `x`, the set of nodes true at `x`
exists. -/
theorem exists_truthSet {T l : M} (hT : IsBoolTree T l) (x : M) : ∃ E, IsTruthSet T l x E := by
  obtain ⟨C, hC⟩ := separation_exists (T ×ˢ T) (fun p => ∃ t s, p = ⟨t, s⟩ₖ ∧ IsChild T s t)
    (by
      clear * -
      refine .exs (.exs (.and (by definability) ?_))
      exact Language.DefinableRel₃.comp (P := IsChild) (Language.DefinableFunction.const T)
        (Language.DefinableFunction.projection _) (Language.DefinableFunction.projection _))
  have hC' : ∀ t s, ⟨t, s⟩ₖ ∈ C ↔ (t ∈ T ∧ s ∈ T) ∧ IsChild T s t := fun t s => by
    rw [hC, kpair_mem_iff]
    refine and_congr_right' ⟨?_, fun h => ⟨t, s, rfl, h⟩⟩
    rintro ⟨t', s', h, h'⟩
    obtain ⟨rfl, rfl⟩ := kpair_iff.1 h
    exact h'
  have hwf : WellFoundedOn T C := fun S hS hne => by
    obtain ⟨s, hs, h⟩ := child_wf hT.2.1 hS hne
    exact ⟨s, hs, fun t ht hts => h t ht ((hC' t s).1 hts).2⟩
  obtain ⟨ρ, hρ⟩ := exists_rank hwf
  exact exists_truthSet_of_rank hT x (fun s hs => (hρ.2.2 s hs).1) fun s hs t ht =>
    hρ.lt hs (isChild_iff.1 ht).1 ((hC' t s).2 ⟨⟨(isChild_iff.1 ht).1, hs⟩, ht⟩)

end ADPlus
