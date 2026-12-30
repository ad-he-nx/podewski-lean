module

public import MinimalFields.DimensionAlgebra
public import MinimalFields.Cofinal
public import MinimalFields.Expansion

@[expose] public section

/-!
# Podewski's conjecture in characteristic zero (UP0540)

The hypothesis is the finite/cofinite property for unary sets definable
with parameters in the given field, with its own ring operations. It makes
no assertion about elementary extensions. See `UP0540` for the polynomial
form and `MF.algebraicallyClosed` for the corresponding typeclass statement.
-/

open Filter FirstOrder

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

namespace MF
variable {K : Type*} [Field K] [CharZero K]

/-- The noncommuting case is impossible. -/
theorem no_cofinal_family (hm : Minimal K) {B : K → K → Prop}
    (hB : CofinalFamily B) : False := by
  have h := Expansion.no_cofinal_expansion K Language.ring (Language.LHom.id Language.ring)
    (fun s hs => hm (fun x => x ∈ s) (Set.Definable.preimage_comp (fun _ : Fin 1 => ()) hs))
    1 (fun b x => B (b 0) x)
    (hB.defn.comp (DF.proj (ι := Fin 1 ⊕ Unit) (.inl 0)) (DF.proj (ι := Fin 1 ⊕ Unit) (.inr ()))) (fun b => hB.fin (b 0))
  apply h
  intro s
  obtain ⟨b,hb⟩ := hB.cover s
  exact ⟨fun _ => b,hb⟩

/-- In a minimal field of characteristic zero, the cofinite quantifiers
commute on binary definable relations with parameters. -/
theorem commute (hm : Minimal K) : Dimension.Commutes K := by
  intro P hp hxy
  by_contra hyx
  obtain ⟨B,hB⟩ := hm.family hp hxy hyx
  exact no_cofinal_family hm hB

theorem Minimal.isAlgClosed (hm : Minimal K) : IsAlgClosed K :=
  isAlgClosed_of_commute hm (commute hm)

end MF

/-- Conversion between the single variable conventions of the internal
lemmas and mathlib. Both permit every field element as a parameter. -/
theorem MF.minimal_iff (K : Type*) [Field K] :
    MF.Minimal K ↔ ∀ s : Set K, (Set.univ : Set K).Definable₁ Language.ring s →
      s.Finite ∨ sᶜ.Finite := by
  constructor
  · intro hm s h
    exact hm (fun x => x ∈ s) (Set.Definable.preimage_comp (fun _ : Fin 1 => ()) h)
  · intro hm p h
    exact hm {x | p x} (Set.Definable.preimage_comp (fun _ : Unit => (0 : Fin 1)) h)

/-- Every minimal field of characteristic zero is algebraically closed. -/
theorem MF.algebraicallyClosed (K : Type*) [Field K] [CharZero K]
    (hmin : ∀ s : Set K, (Set.univ : Set K).Definable₁ Language.ring s →
      s.Finite ∨ sᶜ.Finite) : IsAlgClosed K :=
  ((MF.minimal_iff K).mpr hmin).isAlgClosed

/-- UP0540. Every nonconstant polynomial over a characteristic-zero field
with the unary finite/cofinite property has a root in that field. -/
theorem UP0540 (K : Type*) [Field K] [CharZero K]
    (hmin : ∀ s : Set K, (Set.univ : Set K).Definable₁ Language.ring s →
      s.Finite ∨ sᶜ.Finite)
    (p : Polynomial K) (hp : 0 < p.natDegree) : ∃ x : K, p.eval x = 0 := by
  have : IsAlgClosed K := MF.algebraicallyClosed K hmin
  exact IsAlgClosed.exists_root p (Polynomial.natDegree_pos_iff_degree_pos.mp hp).ne'

/-- The same result using a finite set of parameters for each formula and
stating nonconstancy by exclusion of every constant polynomial. -/
theorem UP0540_finite_parameters (K : Type*) [Field K] [CharZero K]
    (hmin : ∀ (A : Finset K) (s : Set K),
      (A : Set K).Definable₁ Language.ring s → s.Finite ∨ sᶜ.Finite)
    (p : Polynomial K) (hp : ∀ c : K, p ≠ Polynomial.C c) :
    ∃ x : K, p.eval x = 0 := by
  refine UP0540 K ?_ p (Nat.pos_of_ne_zero fun he =>
    hp _ (Polynomial.eq_C_of_natDegree_eq_zero he))
  intro s hs
  obtain ⟨A, _, ha⟩ := Set.definable_iff_finitely_definable.mp hs
  exact hmin A s ha
