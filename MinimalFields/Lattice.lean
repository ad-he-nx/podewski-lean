module

public import MinimalFields.LatticeOperators
public import MinimalFields.LatticeMany

@[expose] public section

/-!
# A simultaneous test on square roots

Push the pair of lattice points forward by evaluation. Their midpoint and
half-step are independent of the label. The individual tests therefore use
one common translate and one common multiplier.
-/

open Filter Finset

namespace MF

/-- A fixed positive fraction of the labelled square-root fibres are
distinguished by a single translated and rescaled finite-set test for
infinitely many parameters. -/
theorem simultaneous {K : Type*} [Field K] [CharZero K]
    {ι : Type*} (B : ι → K → Prop) (hfin : ∀ c, {x | B c x}.Finite)
    (hcof : ∀ s : Finset K, ∃ c, ∀ x ∈ s, B c x)
    (hpow : ∀ x : K, ∃ y : K, y ^ 2 = x) :
    ∀ k : ℕ, k ≠ 0 → ∃ᶠ t : K in cofinite, ∃ A : Finset ℕ,
      A ⊆ range k ∧ k ≤ 4096 * A.card ∧ ∃ (c : ι) (z v : K), ∀ i ∈ A,
        ∃ y : K, y ^ 2 = t - 4 * (i : K) ∧ (B c (z + v * y) ↔ ¬B c (z + v * -y)) := by
  intro k hk
  have hi : Function.Injective (fun N : ℕ => 4 * (N : K) + 1) := by
    intro m n e
    exact Nat.cast_injective (mul_left_cancel₀ (by norm_num : (4 : K) ≠ 0)
      (add_right_cancel e))
  apply (hi.tendsto_cofinite.mono_left atTop_le_cofinite).frequently
  apply Eventually.frequently
  filter_upwards [Lattice.makeBlock hpow k] with N hN
  obtain ⟨E, _, ⟨D⟩⟩ := hN
  obtain ⟨A, hA, c, z, v, h⟩ := D.many B hfin hcof hk
  let Z := D.ev z + D.ev v / 2
  let V := D.ev v / 2
  refine ⟨A.image Fin.val, ?_, ?_, c, Z, V, ?_⟩
  · intro j hj
    obtain ⟨i, _, rfl⟩ := mem_image.mp hj
    exact mem_range.mpr i.isLt
  · rwa [card_image_of_injective _ Fin.val_injective]
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    refine ⟨D.r i, D.rsq i, ?_⟩
    have ep : Z + V * D.r i = D.ev (z + v + D.H i v) := by
      unfold Z V
      rw [map_add, map_add]
      linear_combination -(D.hev i v) / 2
    have en : Z + V * -D.r i = D.ev (z - D.H i v) := by
      unfold Z V
      rw [map_sub]
      linear_combination (D.hev i v) / 2
    rw [ep, en]
    exact iff_of_true (h i hi).1 (h i hi).2

end MF
