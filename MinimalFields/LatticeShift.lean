module

public import MinimalFields.LatticeGaussian
public import MinimalFields.LatticeEstimate

@[expose] public section

/-!
# Comparing cosets under a wide lattice Gaussian

We write the width parameter as an inverse variance. A fixed translation of
the lattice costs at most a factor of two if we first shrink the width very
slightly. This pointwise estimate, summed over residue classes, supplies
uniform bounds for every fixed finite quotient.
-/

open Filter Topology Real Finset
noncomputable section
namespace MF.Lattice

variable {E I : Type} [Fintype E] {w : E → ℝ} {c : ℝ}

lemma gauss_summable (hw : ∀ i, 0 < w i) {t : ℝ} (ht : 0 < t) :
    Summable (gauss w t) := (hasSum_gauss hw ht).summable

lemma gauss_total_pos (hw : ∀ i, 0 < w i) {t : ℝ} (ht : 0 < t) :
    0 < total (gauss w t) :=
  (gauss_summable hw ht).tsum_pos (fun _ => (gauss_pos _ _ _).le) 0 (gauss_pos _ _ _)

lemma gauss_scale (hw : ∀ i, 0 < w i) (hc : 1 < c) (hsmall : c ^ Fintype.card E ≤ 2)
    {t : ℝ} (ht : 0 < t) :
    total (gauss w t) ≤ 2 * total (gauss w (c ^ 2 * t)) := by
  refine (gauss_sum_scale hw ht hc.le).trans ?_
  exact mul_le_mul_of_nonneg_right hsmall (total_nonneg (fun _ => (gauss_pos _ _ _).le))

lemma sq_add_bound {d : ℝ} (hd : 1 < d) (x y : ℝ) :
    (x + y)^2 ≤ d * x^2 + d / (d - 1) * y^2 := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hd)
  field_simp
  nlinarith [sq_nonneg ((d - 1) * x - y)]

lemma form_add_le (hw : ∀ i, 0 < w i) {d : ℝ} (hd : 1 < d) (x y : V E) :
    form w (x + y) ≤ d * form w x + d / (d - 1) * form w y := by
  unfold form
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [Pi.add_apply, Int.cast_add]
  linarith only [mul_le_mul_of_nonneg_left (sq_add_bound hd (x i) (y i)) (hw i).le]

lemma gauss_shift (hw : ∀ i, 0 < w i) (hc : 1 < c) (a : V E) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x : V E, gauss w (c ^ 2 * t) x ≤ 2 * gauss w t (x + a) := by
  let k := c^2 / (c^2 - 1) * form w a
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, exp (π * t * k) < 2 := by
    have h : Continuous (fun t : ℝ => exp (π * t * k)) := by fun_prop
    exact h.continuousWithinAt.eventually (gt_mem_nhds (by simp))
  filter_upwards [he, self_mem_nhdsWithin] with t ht ht0 x
  have ht' : 0 < t := ht0
  apply le_trans _ (mul_le_mul_of_nonneg_right ht.le (gauss_pos _ _ _).le)
  unfold gauss
  rw [← exp_add]
  apply exp_monotone
  have hd : 1 < c^2 := one_lt_pow₀ hc (by decide)
  have hk : form w (x + a) ≤ c^2 * form w x + k := form_add_le hw hd x a
  linarith only [mul_le_mul_of_nonneg_left hk (mul_pos pi_pos ht').le]

lemma mass_shift (hw : ∀ i, 0 < w i) (hc : 1 < c) (a : V E) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ p q : V E → Prop, (∀ x, p x → q (x + a)) →
      mass (gauss w (c ^ 2 * t)) p ≤ 2 * mass (gauss w t) q := by
  classical
  filter_upwards [gauss_shift hw hc a, self_mem_nhdsWithin] with t ht ht0 p q hpq
  have ht' : 0 < t := ht0
  have hc' : 0 < c := by linarith
  have hs := cut_summable (gauss_summable hw ht') q
  let e := Equiv.addRight a
  unfold mass
  rw [← e.tsum_eq (cut (gauss w t) q), ← tsum_mul_left]
  refine (cut_summable (gauss_summable hw (by positivity)) p).tsum_le_tsum ?_
    ((hs.comp_injective e.injective).mul_left 2)
  intro x
  by_cases hx : p x
  · have hq : q (e x) := hpq x hx
    simpa only [cut, hx, hq, ite_true] using! ht x
  · have hn := cut_nonneg (fun y => (gauss_pos w t y).le) q (e x)
    simpa only [cut, hx, ite_false] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hn

lemma tendsto_div_pos_zero {d : ℝ} (hd : 0 < d) :
    Tendsto (fun t : ℝ => t / d) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · simpa only [id_eq, zero_div] using
      (continuous_id.continuousWithinAt (x := (0 : ℝ)) (s := Set.Ioi 0)).tendsto.div_const d
  · filter_upwards [self_mem_nhdsWithin] with t ht using div_pos ht hd

variable [AddCommGroup I] [Fintype I]

lemma regular_gauss (hw : ∀ i, 0 < w i) (hc : 1 < c) (hsmall : c ^ Fintype.card E ≤ 2)
    (f : V E →+ I) (hf : Function.Surjective f) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Regular (gauss w t) f := by
  have hc' : 0 < c^2 := sq_pos_of_pos (by linarith)
  let cell (t : ℝ) (i : I) := mass (gauss w t) (fun x => f x = i)
  have shift : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i j, cell (c^2*t) i ≤ 2 * cell t j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    obtain ⟨a, ha⟩ := hf (j - i)
    filter_upwards [mass_shift hw hc a] with t ht
    apply ht
    intro x hx
    rw [map_add, hx, ha, add_sub_cancel]
  filter_upwards [shift, (tendsto_div_pos_zero hc').eventually shift, self_mem_nhdsWithin]
    with t ht ht' ht0
  have ht0' : 0 < t := ht0
  have ht1 := mul_pos hc' ht0'
  have ht2 := div_pos ht0' hc'
  have hdiv : c^2 * (t / c^2) = t := mul_div_cancel₀ _ hc'.ne'
  constructor
  · intro j
    have hl := gauss_scale hw hc hsmall ht0'
    rw [← mass_fibers (gauss_summable hw ht1) f] at hl
    have hu := sum_le_sum (s := univ) (fun i _ => ht i j)
    simp only [sum_const, card_univ, nsmul_eq_mul, cell] at hu
    linarith
  · intro i
    have hl := gauss_scale hw hc hsmall ht2
    have hu := sum_le_sum (s := univ) (fun j _ => ht' i j)
    simp only [sum_const, card_univ, nsmul_eq_mul, cell, ← mul_sum,
      mass_fibers (gauss_summable hw ht2), hdiv] at hu
    rw [hdiv] at hl
    linarith

end MF.Lattice
