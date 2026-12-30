module

public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.Definability
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Podewski's conjecture in characteristic zero

Both statements refer to definability with parameters from the field itself.
A formula has only finitely many parameters, even when every element of the
field is available as a parameter.
-/

@[expose] public section

open FirstOrder

namespace Podewski

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- Theorem 1. Minimality in the language of rings implies that every
nonconstant polynomial over the field has a root in the field. -/
theorem polynomial_root (F : Type*) [Field F] [CharZero F]
    (hmin : ∀ s : Set F, (Set.univ : Set F).Definable₁ Language.ring s →
      s.Finite ∨ sᶜ.Finite)
    (p : Polynomial F) (hp : 0 < p.natDegree) :
    ∃ x : F, p.eval x = 0 := by
  sorry

/-- Theorem 2. In a minimal expansion of a field of characteristic zero,
every uniformly definable family of finite sets misses some finite set,
in the sense that no member contains it. The unit coordinate
of the relation is the element, and the m others index the family. -/
theorem no_cofinal_family (F : Type*) [Field F] [CharZero F]
    (L : Language) [L.Structure F] (i : Language.ring →ᴸ L) [i.IsExpansionOn F]
    (hmin : ∀ s : Set F, (Set.univ : Set F).Definable₁ L s → s.Finite ∨ sᶜ.Finite)
    (m : ℕ) (B : (Fin m → F) → F → Prop)
    (hdef : (Set.univ : Set F).Definable L
      {v : Fin m ⊕ Unit → F | B (v ∘ Sum.inl) (v (.inr ()))})
    (hfin : ∀ b, {x | B b x}.Finite) :
    ¬ ∀ s : Finset F, ∃ b, ∀ x ∈ s, B b x := by
  sorry

end Podewski
