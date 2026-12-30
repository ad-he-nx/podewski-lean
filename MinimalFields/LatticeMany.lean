module

public import MinimalFields.LatticeBalance
public import MinimalFields.LatticeCollect

@[expose] public section

/-! # Dense simultaneous disagreement on the square-root fibres -/

open Filter Topology Finset
noncomputable section
namespace MF.Lattice.Block

universe u

variable {K : Type u} [Field K] [CharZero K] {k N : ℕ} {E : Type} [Fintype E]
variable (D : Block K k N E)

theorem many {ι : Type*} (B : ι → K → Prop) (hfin : ∀ c, {x | B c x}.Finite)
    (hcof : ∀ s : Finset K, ∃ c, ∀ x ∈ s, B c x) (hk : k ≠ 0) :
    ∃ A : Finset (Fin k), k ≤ 4096 * A.card ∧
      ∃ c : ι, ∃ z v : V E, ∀ i ∈ A, B c (D.ev (z + v + D.H i v)) ∧
        ¬ B c (D.ev (z - D.H i v)) := by
  let a : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
  by_cases hk' : 2 ≤ k
  · have hf := (D.balance B hfin hcof).and_eventually
      (D.eventually_good.and (eventually_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioi 0))
    obtain ⟨t, ⟨b, hb⟩, hu, ht⟩ := hf.exists
    have hc : 0 < D.c := zero_lt_one.trans D.hc
    let p : V E → Prop := fun x => B b (D.ev x)
    obtain ⟨A, hA, ⟨z, v⟩, h⟩ :=
      collect (D.wt_pos a (t / D.c)) (D.wt_summable a (div_pos ht hc))
        (fun i => D.test i p) hk' (D.pair_signal ht hu hb a)
    exact ⟨A, hA, b, z, v, h⟩
  · obtain ⟨b, hb⟩ := hcof {0}
    have hr : -D.r a ≠ 0 := by
      apply neg_ne_zero.mpr
      intro he
      have hh := D.rsq a
      simp only [he, a, Nat.cast_zero, mul_zero, sub_zero, zero_pow
        (by decide : 2 ≠ 0)] at hh
      exact (by exact_mod_cast (show 0 ≠ 4 * N + 1 by omega) :
        (0 : K) ≠ 4 * (N : K) + 1) hh
    obtain ⟨_, ⟨v, rfl⟩, hv⟩ := D.he.exists_notMem_finite
      ((hfin b).preimage (mul_right_injective₀ hr).injOn)
    refine ⟨{a}, by rw [card_singleton]; omega, b, -v - D.H a v, v, ?_⟩
    intro i hi
    obtain rfl := mem_singleton.mp hi
    constructor
    · rw [show -v - D.H a v + v + D.H a v = 0 by abel, map_zero]
      exact hb 0 (mem_singleton_self _)
    · rw [map_sub, map_sub, map_neg, show -D.ev v - D.ev (D.H a v) - D.ev (D.H a v) =
          -D.r a * D.ev v by rw [neg_mul, ← D.hev a v]; ring]
      exact hv

end MF.Lattice.Block
