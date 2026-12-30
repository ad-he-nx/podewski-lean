module

public import MinimalFields.Expansion.Intervals
public import MinimalFields.Lattice

@[expose] public section

/-!
# No definable cofinal family of finite sets in a minimal field expansion

The theorem applies to each language extending the ring language and every
finite length of the indexing tuple. The more general formulation also
allows structures where the operations are definable with parameters.
-/

open FirstOrder FirstOrder.Language

namespace MF.Expansion

variable {K : Type*} [Field K] [CharZero K] {Λ : Language} [Λ.Structure K]

theorem no_cofinal_family [RingOperations Λ K] (hm : Minimal Λ K)
    {ρ : Type*} [Finite ρ] {B : (ρ → K) → K → Prop} (hB : CofinalFamily Λ B) : False := by
  have h := MF.simultaneous B hB.fin hB.cover hm.squares
  exact not_selectable (C := 4096) hm hB fun k hk =>
    selectable_of_frequent hm hB (h k hk)

/-- Any finite index type can be used for the parameter tuple. The family
relation is one definable set in the index variables and the element variable.
The extra unit coordinate is the latter. -/
theorem no_cofinal_of_definable_operations
    (hadd : (Set.univ : Set K).DefinableFun Λ (fun x : Fin 2 → K => x 0 + x 1))
    (hmul : (Set.univ : Set K).DefinableFun Λ (fun x : Fin 2 → K => x 0 * x 1))
    (hneg : (Set.univ : Set K).DefinableFun Λ (fun x : Fin 1 → K => -x 0))
    (hmin : ∀ s : Set K, (Set.univ : Set K).Definable₁ Λ s → s.Finite ∨ sᶜ.Finite)
    {ρ : Type*} [Finite ρ] (B : (ρ → K) → K → Prop)
    (hd : (Set.univ : Set K).Definable Λ
      {x : ρ ⊕ Unit → K | B (x ∘ Sum.inl) (x (.inr ()))})
    (hf : ∀ b, {x | B b x}.Finite) :
    ¬ ∀ s : Finset K, ∃ b, ∀ x ∈ s, B b x := by
  let : RingOperations Λ K := ⟨hadd, hmul, hneg⟩
  have hm : Minimal Λ K :=
    fun p h => hmin {x | p x} (Set.Definable.preimage_comp (fun _ : Unit => (0 : Fin 1)) h)
  exact fun hc => no_cofinal_family (B := B) hm ⟨hd, hf, hc⟩

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- Theorem 2. In any minimal expansion of a characteristic-zero field,
a uniformly definable family of finite subsets, indexed by tuples of any
fixed finite length, misses some finite set under inclusion. -/
theorem no_cofinal_expansion (K : Type*) [Field K] [CharZero K]
    (Λ : Language) [Λ.Structure K] (φ : Language.ring →ᴸ Λ) [φ.IsExpansionOn K]
    (hmin : ∀ s : Set K, (Set.univ : Set K).Definable₁ Λ s → s.Finite ∨ sᶜ.Finite)
    (n : ℕ) (B : (Fin n → K) → K → Prop)
    (hd : (Set.univ : Set K).Definable Λ
      {x : Fin n ⊕ Unit → K | B (x ∘ Sum.inl) (x (.inr ()))})
    (hf : ∀ b, {x | B b x}.Finite) :
    ¬ ∀ s : Finset K, ∃ b, ∀ x ∈ s, B b x := by
  have ha : (Set.univ : Set K).DefinableFun Language.ring (fun x : Fin 2 → K => x 0 + x 1) :=
    Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol Ring.addFunc)
  have hm : (Set.univ : Set K).DefinableFun Language.ring (fun x : Fin 2 → K => x 0 * x 1) :=
    Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol Ring.mulFunc)
  have hn : (Set.univ : Set K).DefinableFun Language.ring (fun x : Fin 1 → K => -x 0) :=
    Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol Ring.negFunc)
  exact no_cofinal_of_definable_operations
    (Set.Definable.map_expansion ha φ) (Set.Definable.map_expansion hm φ)
    (Set.Definable.map_expansion hn φ) hmin B hd hf

end MF.Expansion
