module

public import MinimalFields

@[expose] public section

/-!
The consumer statement only uses mathlib notions. Spell out the structure
to prevent quantifying over an arbitrary interpretation of the ring language.
-/
open FirstOrder

example (K : Type*) [Field K] [CharZero K] :
    letI := Ring.compatibleRingOfRing K
    (∀ S : Set K, Set.Definable₁ (Set.univ : Set K) Language.ring S →
      S.Finite ∨ Sᶜ.Finite) →
    ∀ p : Polynomial K, 0 < p.natDegree → ∃ x : K, p.eval x = 0 :=
  UP0540 K

example (K : Type*) [Field K] [CharZero K] :
    letI := Ring.compatibleRingOfRing K
    (∀ S : Set K, Set.Definable₁ (Set.univ : Set K) Language.ring S →
      S.Finite ∨ Sᶜ.Finite) → IsAlgClosed K :=
  MF.algebraicallyClosed K

#check UP0540
#check MF.Expansion.no_cofinal_expansion
#print axioms MF.Expansion.no_cofinal_expansion
#print axioms MF.Expansion.eventually_rotation
#print axioms MF.simultaneous
#print axioms MF.difference_interval
#print axioms MF.no_cofinal_family
#print axioms MF.isAlgClosed_of_commute
#print axioms MF.algebraicallyClosed
#print axioms UP0540
#print axioms UP0540_finite_parameters
