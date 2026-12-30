module

public import MinimalFields.LatticeResidues
public import MinimalFields.LatticeShift

@[expose] public section

/-!
# Comparing simultaneous and single-label tests

For each label the two endpoints have a product Gaussian weight restricted to
a common residue class. To compare all labels, we take a reference pair at a
slightly wider scale. This dominates every single-label weight pointwise.
-/

open Filter Topology Real Finset
noncomputable section
namespace MF.Lattice.Block

universe u

variable {K : Type u} [Field K] {k N : ℕ} {E : Type} [Fintype E]
variable (D : Block K k N E)

def wt (i : Fin k) (t : ℝ) (z : V E × V E) := joint (gauss D.w t) (D.pair i z)

def test (i : Fin k) (p : V E → Prop) (z : V E × V E) :=
  p (D.pair i z).1 ∧ ¬ p (D.pair i z).2

lemma wt_pos (i : Fin k) (t : ℝ) (z : V E × V E) :
    0 < D.wt i t z := mul_pos (gauss_pos _ _ _) (gauss_pos _ _ _)

lemma wt_summable (i : Fin k) {t : ℝ} (ht : 0 < t) : Summable (D.wt i t) :=
  (joint_summable (gauss_summable D.hw ht)).comp_injective (D.pair_inj i)

lemma wt_le (i j : Fin k) {t : ℝ} (ht : 0 < t) (z : V E × V E) :
    D.wt i t z ≤ D.wt j (t / D.c) z := by
  have hc : 0 < D.c := zero_lt_one.trans D.hc
  unfold wt joint gauss pair
  rw [← exp_add, ← exp_add]
  apply exp_monotone
  simp only
  apply le_of_mul_le_mul_left _ hc
  field_simp
  linarith only [D.hcomp j i z.1 z.2]

lemma mass_pull (i : Fin k) (t : ℝ) (p : V E × V E → Prop) :
    mass (D.wt i t) (fun z => p (D.pair i z)) =
    mass (joint (gauss D.w t)) (fun x => collide (D.res i) x ∧ p x) := by
  classical
  unfold mass
  rw [← (D.pair_inj i).tsum_eq (f := cut (joint (gauss D.w t))
    (fun x => collide (D.res i) x ∧ p x)) ?_]
  · apply tsum_congr
    intro z
    have hc : collide (D.res i) (D.pair i z) := by
      change D.pair i z ∈ {x | collide (D.res i) x}
      rw [← D.pair_range]
      exact Set.mem_range_self _
    simp [cut, hc, wt]
  · rw [D.pair_range]
    intro x hx
    by_contra hn
    exact hx (by simp [cut, show ¬ collide (D.res i) x from hn])

lemma signal_eq (i : Fin k) (t : ℝ) (p : V E → Prop) :
    signal (gauss D.w t) (D.res i) p = mass (D.wt i t) (D.test i p) :=
  (D.mass_pull i t (fun x => p x.1 ∧ ¬ p x.2)).symm

lemma total_eq (i : Fin k) (t : ℝ) :
    total (D.wt i t) = mass (joint (gauss D.w t)) (collide (D.res i)) := by
  have h := D.mass_pull i t (fun _ => True)
  simp only [and_true] at h
  simpa [mass, total, cut] using h

lemma mass_test_le (i j : Fin k) {t : ℝ} (ht : 0 < t) (p : V E → Prop) :
    signal (gauss D.w t) (D.res i) p ≤ mass (D.wt j (t / D.c)) (D.test i p) := by
  rw [D.signal_eq]
  have hc : 0 < D.c := zero_lt_one.trans D.hc
  exact (cut_summable (D.wt_summable i ht) _).tsum_le_tsum (fun z => by
    by_cases hz : D.test i p z
    · simp [cut, hz, D.wt_le i j ht z]
    · simp [cut, hz]) (cut_summable (D.wt_summable j (div_pos ht hc)) _)

lemma wt_bound (i j : Fin k) {t : ℝ} (ht : 0 < t)
    (hi : Regular (gauss D.w (t / D.c ^ 2)) (D.res i)) :
    (Fintype.card (D.Q i) : ℝ) * total (D.wt j (t / D.c)) ≤
      16 * total (gauss D.w t) ^ 2 := by
  have hc : 0 < D.c := zero_lt_one.trans D.hc
  have hu := div_pos ht (sq_pos_of_pos hc)
  have he : t / D.c ^ 2 = t / D.c / D.c := by field_simp
  have ht' : total (D.wt j (t / D.c)) ≤ total (D.wt i (t / D.c ^ 2)) := by
    apply (D.wt_summable j (div_pos ht hc)).tsum_le_tsum _ (D.wt_summable i hu)
    rw [he]
    exact D.wt_le j i (div_pos ht hc)
  have hs := gauss_scale D.hw D.hc D.hcsmall hu
  rw [mul_div_cancel₀ _ (sq_pos_of_pos hc).ne'] at hs
  refine (mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg _)).trans ?_
  rw [D.total_eq]
  refine (collision_bound (fun _ => (gauss_pos _ _ _).le) (gauss_summable D.hw hu) hi).trans ?_
  nlinarith [sq_le_sq' (show -(2 * total (gauss D.w t)) ≤ total (gauss D.w (t / D.c ^ 2))
    by linarith [gauss_total_pos D.hw ht, gauss_total_pos D.hw hu]) hs]


def Good (t : ℝ) : Prop :=
  (∀ i, Regular (gauss D.w t) (D.res i)) ∧
  (∀ i, Regular (gauss D.w (t / D.c ^ 2)) (D.res i)) ∧
  (∀ i j : Fin k, i.val + 1 = j.val →
    Regular (gauss D.w t) (fun x => (D.res i x, D.res j x)))

lemma eventually_good : ∀ᶠ t : ℝ in 𝓝[>] 0, D.Good t := by
  have hc : 0 < D.c := zero_lt_one.trans D.hc
  have h : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, Regular (gauss D.w t) (D.res i) :=
    eventually_all.mpr fun i => regular_gauss D.hw D.hc D.hcsmall (D.res i) (D.res_surj i)
  refine h.and (((tendsto_div_pos_zero (sq_pos_of_pos hc)).eventually h).and ?_)
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases hij : i.val + 1 = j.val
  · filter_upwards [regular_gauss D.hw D.hc D.hcsmall _ (D.res_pair i j hij)]
      with t ht _ using ht
  · exact Eventually.of_forall (fun _ h => (hij h).elim)

lemma pair_signal {t : ℝ} (ht : 0 < t) (hu : D.Good t)
    {p : V E → Prop} (hp : mass (gauss D.w t) p = total (gauss D.w t) / 2)
    (a i j : Fin k) (hij : i.val + 1 = j.val) :
    total (D.wt a (t / D.c)) ≤
      1024 * (mass (D.wt a (t / D.c)) (D.test i p) + mass (D.wt a (t / D.c)) (D.test j p)) := by
  have hT := gauss_total_pos D.hw ht
  have hW := total_nonneg (fun z => (D.wt_pos a (t / D.c) z).le)
  have lower := signal_bound (fun _ => (gauss_pos _ _ _).le) (gauss_summable D.hw ht) hT
    (hu.1 i) (hu.1 j) (hu.2.2 i j hij) hp
  have hSi : 0 ≤ signal (gauss D.w t) (D.res i) p := by
    rw [D.signal_eq]
    exact mass_nonneg (fun _ => (D.wt_pos _ _ _).le) _
  have hSj : 0 ≤ signal (gauss D.w t) (D.res j) p := by
    rw [D.signal_eq]
    exact mass_nonneg (fun _ => (D.wt_pos _ _ _).le) _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add (D.mass_test_le i a ht p) (D.mass_test_le j a ht p)) (by norm_num))
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hT)
  linarith only [mul_le_mul_of_nonneg_right lower hW,
    mul_le_mul_of_nonneg_right (D.wt_bound i a ht (hu.2.1 i)) hSi,
    mul_le_mul_of_nonneg_right (D.wt_bound j a ht (hu.2.1 j)) hSj]

end MF.Lattice.Block
