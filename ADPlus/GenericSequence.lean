import ADPlus.DecidedSets

/-!
# Descending sequences that meet countably many dense sets

`exists_generic_sequence`: let `P` be a countable set with a definable relation `E` and `D_i`,
`i ∈ ω`, sets such that every `p ∈ P` has an `E`-successor in `P ∩ D_i`. Then from every `p₀ ∈ P`
there is a sequence in `P` with `E (p_n) (p_{n+1})` and `p_{n+1} ∈ D_n` for all `n`. No choice is
used. -/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

lemma exists_code_of_countable {P : M} (hP : ∃ e : M, IsEnum e P) :
    ∃ c ∈ (ω : M) ^ P, ∀ s ∈ P, ∀ t ∈ P, c ‘ s = c ‘ t → s = t := by
  obtain ⟨e, he⟩ := hP
  obtain ⟨c, hc, h⟩ := exists_code_of_enum he
  exact ⟨c, hc, fun s hs t ht hst => by rw [← h s hs, ← h t ht, hst]⟩

theorem exists_generic_sequence {P p₀ : M} (hP : ∃ e : M, IsEnum e P) (hp₀ : p₀ ∈ P)
    (E D : M → M → Prop)
    (hE : ℒₛₑₜ-relation E) (hD : ℒₛₑₜ-relation D)
    (h : ∀ i ∈ (ω : M), ∀ p ∈ P, ∃ p' ∈ P, E p p' ∧ D i p') :
    ∃ f ∈ P ^ (ω : M), f ‘ 0 = p₀ ∧ ∀ n ∈ (ω : M), E (f ‘ n) (f ‘ (succ n)) ∧ D n (f ‘ (succ n)) :=
        by
  obtain ⟨c, hc, hci⟩ := exists_code_of_countable hP
  obtain ⟨G, hG, hGs⟩ := exists_select (X := (ω : M) ×ˢ P) hc hci
    (fun x p' => E (kpair.π₂ x) p' ∧ D (kpair.π₁ x) p') (by clear * - hE hD; definability)
        fun x hx => by
      obtain ⟨n, hn, p, hp, rfl⟩ := mem_prod_iff.1 hx
      simpa using h n hn p hp
  obtain ⟨f, hf, hf0, hfs⟩ := exists_natRec (X := P) (a := p₀) (fun n z => G ‘ ⟨n, z⟩ₖ)
    (by clear * -; definability) hp₀ fun n hn z hz => value_mem hG (kpair_mem_iff.2 ⟨hn, hz⟩)
  refine ⟨f, hf, hf0, fun n hn => ?_⟩
  have := hGs _ (kpair_mem_iff.2 ⟨hn, value_mem hf hn⟩)
  simpa [hfs n hn] using this

end ADPlus
