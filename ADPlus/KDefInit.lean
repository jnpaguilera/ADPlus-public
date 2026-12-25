import ADPlus.Constructible

/-!
# Definability from parameters in a given class

Foundation's `Definable` allows arbitrary parameters from the model `M`. To work with ordinal
definability we must know where the parameters come from. `KDef K P` says that the relation `P` on
`M` is defined by a formula whose parameters belong to `K`; `K` is a set in Lean of elements of `M`,
for example the class of the ordinals, or the class of all sets definable from ordinals and a given
set. For `K = ∅` this is definability without parameters.

The tactic `kdefinability` proves such statements in the same way as Foundation's tactic
`definability`. The instances for the basic operations of set theory follow from Foundation's
explicit formulas for them.
-/

universe u

declare_aesop_rule_sets [KDefinability]
