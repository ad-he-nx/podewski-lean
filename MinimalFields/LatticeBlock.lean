module

public import MinimalFields.LatticeGaussian

@[expose] public section

/-! # Interface between the integral operators and the discrete estimates -/

noncomputable section
namespace MF.Lattice

universe u

structure Block (K : Type u) [Field K] (k N : ℕ) (E : Type) [Fintype E] where
  w : E → ℝ
  hw : ∀ e, 0 < w e
  H : Fin k → V E →+ V E
  Hsq : ∀ i x, H i (H i x) + H i x = ((N:ℤ) - i.val) • x
  ev : V E →+ K
  he : (Set.range ev).Infinite
  r : Fin k → K
  rsq : ∀ i, r i ^ 2 = 4 * (N:K) + 1 - 4 * (i.val : K)
  hev : ∀ i x, 2 * ev (H i x) + ev x = r i * ev x
  c : ℝ
  hc : 1 < c
  hcsmall : c ^ Fintype.card E ≤ 2
  hcomp : ∀ i j z v, form w (z + v + H i v) + form w (z - H i v) ≤
    c * (form w (z + v + H j v) + form w (z - H j v))

end MF.Lattice
