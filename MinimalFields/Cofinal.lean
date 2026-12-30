module

public import MinimalFields.Basic
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Noncommuting cofinite quantifiers

A failure of commutation produces a family with
one field parameter, whose finite fibres are cofinal among all finite sets.
-/

open Filter
namespace MF

variable {K : Type*} [Field K] [CharZero K]

/-- All fibres are finite and each finite list fits into a fibre. -/
structure CofinalFamily (B : K → K → Prop) : Prop where
  defn : D2 B
  fin : ∀ c, {x | B c x}.Finite
  cover : ∀ s : Finset K, ∃ c, ∀ x ∈ s, B c x

theorem Minimal.family (hm : Minimal K) {P : K → K → Prop} (hp : D2 P)
    (hxy : ∀ᶠ x in cofinite, ∀ᶠ y in cofinite, P x y)
    (hyx : ¬∀ᶠ y in cofinite, ∀ᶠ x in cofinite, P x y) :
    ∃ B : K → K → Prop, CofinalFamily B := by
  let row := fun x => ∀ᶠ y in cofinite, P x y
  let col := fun y => ∀ᶠ x in cofinite, P x y
  have dr : D1 row := by
    unfold D1 row
    apply D.cof hm
    exact hp.comp (DF.proj _) (DF.proj _)
  have dc : D1 col := by
    unfold D1 col
    apply D.cof hm
    exact hp.comp (DF.proj _) (DF.proj _)
  have hcol : ∀ᶠ y in cofinite, ¬col y :=
    ((hm col dc).resolve_right hyx).eventually_cofinite_notMem
  refine ⟨fun y x => ¬ row x ∨ (P x y ∧ ¬ col y), ?_, ?_, ?_⟩
  · unfold D2
    exact (dr.comp (DF.proj _)).not.or
      ((hp.comp (DF.proj _) (DF.proj _)).and (dc.comp (DF.proj _)).not)
  · intro y
    have hr : {x | ¬row x}.Finite := eventually_cofinite.mp hxy
    by_cases h : col y
    · exact hr.subset fun x hx => hx.resolve_right fun he => he.2 h
    · have hp' : D1 (fun x => P x y) := hp.comp (DF.proj ()) (DF.const y)
      have hf := (hm _ hp').resolve_right h
      exact (hr.union hf).subset fun x hx => hx.imp_right And.left
  · intro s
    suffices ∀ᶠ y in cofinite, ∀ x ∈ s, ¬row x ∨ (P x y ∧ ¬col y) from this.exists
    apply (eventually_all_finset s).mpr
    intro x _
    by_cases hr : row x
    · exact (Filter.Eventually.and hr hcol).mono fun _ hy => Or.inr hy
    · exact Eventually.of_forall fun _ => Or.inl hr

end MF
