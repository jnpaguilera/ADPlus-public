import ADPlus.InnerGames
import ADPlus.TruthSets

/-!
# Finite sequences

Facts about finite sequences in a model of ZF, in particular about appending one entry.
`endNode r p` is the last entry of `p`, or `r` if `p` is empty: if `p` is a path in a graph starting
below `r`, this is the node at which it ends.
-/

universe u

namespace ADPlus

open FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped ADPlus.ToFoundation

variable {M : Type u} [setLang.Structure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

lemma restrict_mem_function' {X p m k : M} (hp : p ∈ X ^ m) (hk : k ⊆ m) : p ↾ k ∈ X ^ k := by
  refine mem_function.intro (fun z hz => ?_) fun i hi => ?_
  · obtain ⟨hzq, i, hi, y, rfl⟩ := mem_restrict_iff.1 hz
    exact kpair_mem_iff.2 ⟨hi, (mem_of_mem_functions hp hzq).2⟩
  · exact ⟨p ‘ i, kpair_mem_restrict_iff.2 ⟨kpair_value_mem hp (hk i hi), hi⟩, fun y hy =>
      (value_eq hp (kpair_mem_restrict_iff.1 hy).1).symm⟩

lemma value_restrict' {X p m k i : M} (hp : p ∈ X ^ m) (hk : k ⊆ m) (hi : i ∈ k) :
    (p ↾ k) ‘ i = p ‘ i :=
  value_eq (restrict_mem_function' hp hk)
    (kpair_mem_restrict_iff.2 ⟨kpair_value_mem hp (hk i hi), hi⟩)

lemma append_mem_function {X n s y : M} (hs : s ∈ X ^ n) (hy : y ∈ X) :
    append s y ∈ X ^ succ n := by
  rw [append, domain_eq_of_mem_function hs]; exact insert_mem_function hs hy

lemma append_restrict {X n s y : M} (hs : s ∈ X ^ n) (hy : y ∈ X) : (append s y) ↾ n = s := by
  refine function_ext (restrict_mem_function' (append_mem_function hs hy) (by simp)) hs
    fun i hi z _ hz => ?_
  have h := (kpair_mem_restrict_iff.1 hz).1
  rw [append, domain_eq_of_mem_function hs, mem_insert] at h
  rcases h with h | h
  · exact absurd ((kpair_iff.1 h).1 ▸ hi) (mem_irrefl _)
  · exact h

lemma append_value {X n s y : M} (hs : s ∈ X ^ n) (hy : y ∈ X) : (append s y) ‘ n = y :=
  value_eq (append_mem_function hs hy) (by
    rw [append, domain_eq_of_mem_function hs]; exact mem_insert.2 (.inl rfl))

lemma append_eq {X n t : M} (ht : t ∈ X ^ succ n) : append (t ↾ n) (t ‘ n) = t := by
  have hn : n ⊆ succ n := by simp
  have h₁ := restrict_mem_function' ht hn
  have hy := value_mem ht (mem_succ_self n)
  have h₂ := append_mem_function h₁ hy
  refine function_ext h₂ ht fun i hi z _ hz => ?_
  rw [append, domain_eq_of_mem_function h₁, mem_insert] at hz
  rcases hz with h | h
  · obtain ⟨rfl, rfl⟩ := kpair_iff.1 h; exact kpair_value_mem ht (mem_succ_self _)
  · exact (kpair_mem_restrict_iff.1 h).1

lemma seq_ext {X n s t : M} (hs : s ∈ X ^ n) (ht : t ∈ X ^ n) (h : ∀ k ∈ n, s ‘ k = t ‘ k) :
    s = t := function_ext hs ht fun k hk y _ hy => by
  rw [← value_eq hs hy, h k hk]; exact kpair_value_mem ht hk

lemma mem_finSeq_iff' {X s : M} : s ∈ finSeq X ↔ domain s ∈ (ω : M) ∧ s ∈ X ^ domain s := by
  rw [mem_finSeq_iff]
  constructor
  · rintro ⟨n, hn, hs⟩; rw [domain_eq_of_mem_function hs]; exact ⟨hn, hs⟩
  · rintro ⟨hn, hs⟩; exact ⟨_, hn, hs⟩

lemma empty_mem_finSeq (X : M) : (∅ : M) ∈ finSeq X := mem_finSeq_iff.2
  ⟨∅, empty_mem_ω, mem_function.intro (by simp) (by simp)⟩

lemma isChild_append_iff {T X n s t : M} (hs : s ∈ X ^ n) (hT : T ⊆ finSeq X) :
    IsChild T s t ↔ t ∈ T ∧ ∃ y ∈ X, t = append s y := by
  rw [isChild_iff, domain_eq_of_mem_function hs]
  refine and_congr_right fun ht => ⟨fun ⟨_, h₂, h₃, h₄⟩ => ?_, ?_⟩
  · obtain ⟨m, -, htm⟩ := mem_finSeq_iff.1 (hT t ht)
    obtain rfl : m = succ n := (domain_eq_of_mem_function htm).symm.trans h₃
    exact ⟨t ‘ n, value_mem htm (mem_succ_self n), by rw [h₄, append_eq htm]⟩
  · rintro ⟨y, hy, rfl⟩
    have h := append_mem_function hs hy
    exact ⟨IsFunction.of_mem hs, IsFunction.of_mem h, domain_eq_of_mem_function h,
      (append_restrict hs hy).symm⟩

open Classical in
/-- The last entry of the sequence `p`, and `r` if `p` is empty. For a path `p` in a graph that
starts below `r` this is the node at its end. -/
noncomputable def endNode (r p : M) : M := if domain p = ∅ then r else p ‘ (⋃ˢ domain p)

instance endNode_definable : ℒₛₑₜ-function₂[M] endNode := by
  classical
  have : ℒₛₑₜ-relation₃[M] (fun y r p : M => (domain p = ∅ ∧ y = r) ∨
    (¬ domain p = ∅ ∧ y = p ‘ (⋃ˢ domain p))) := by definability
  refine this.of_iff fun v => ?_
  simp only [endNode, eq_ite_iff]
  exact Iff.rfl

lemma sUnion_succ {n : M} (hn : IsOrdinal n) : ⋃ˢ (succ n) = n := by
  ext z
  rw [mem_sUnion_iff]
  constructor
  · rintro ⟨y, hy, hz⟩
    rcases mem_succ_iff.1 hy with rfl | hy
    · exact hz
    · exact hn.transitive _ hy _ hz
  · intro hz; exact ⟨n, mem_succ_self n, hz⟩

@[simp] lemma endNode_empty (r : M) : endNode r ∅ = r := by simp [endNode]

lemma endNode_append {X r n s y : M} (hn : n ∈ (ω : M)) (hs : s ∈ X ^ n) (hy : y ∈ X) :
    endNode r (append s y) = y := by
  have hd := domain_eq_of_mem_function (append_mem_function hs hy)
  have hne : succ n ≠ ∅ := fun h => not_mem_empty (h ▸ mem_succ_self n)
  rw [endNode, hd, ite_eq_right hne, sUnion_succ (IsOrdinal.nat hn), append_value hs hy]

lemma exists_graph' (X : M) (r : M → M) (hr : ℒₛₑₜ-function₁ r) :
    ∃ f : M, ∀ x ∈ X, f ‘ x = r x := by
  obtain ⟨Y, hY⟩ := replacement_exists X r hr
  obtain ⟨f, hf, h⟩ := exists_graph (X := X) (Y := Y) r hr fun x hx => (hY _).2 ⟨x, hx, rfl⟩
  exact ⟨f, fun x hx => value_eq hf ((h _ _).2 ⟨hx, rfl⟩)⟩

end ADPlus
