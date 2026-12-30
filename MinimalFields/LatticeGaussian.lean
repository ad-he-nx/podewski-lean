module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Discrete Gaussian weights on a free lattice

We use Poisson summation in dimension one only. The theta transformation gives
a dimension-dependent comparison of partition functions at two nearby scales.
-/

open Filter Topology Real Finset

noncomputable section
namespace MF.Lattice

abbrev V (E : Type) := E → ℤ

variable {E : Type} [Fintype E]

lemma hasSum_pi {f : E → ℤ → ℝ} (hf : ∀ i n, 0 ≤ f i n)
    (hs : ∀ i, Summable (f i)) :
    HasSum (fun x : V E => ∏ i, f i (x i)) (∏ i, ∑' n, f i n) := by
  classical
  have hn : ∀ x : V E, 0 ≤ ∏ i, f i (x i) := fun x => prod_nonneg fun i _ => hf i _
  apply hasSum_of_isLUB_of_nonneg _ hn
  constructor
  · rintro _ ⟨s, rfl⟩
    let t := s.biUnion fun x => univ.image x
    have hu : s ⊆ Fintype.piFinset (fun _ : E => t) := by
      intro x hx
      exact Fintype.mem_piFinset.mpr fun i => mem_biUnion.mpr
        ⟨x, hx, mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩
    apply le_trans (sum_le_sum_of_subset_of_nonneg hu (fun x _ _ => hn x))
    rw [sum_prod_piFinset t f]
    exact prod_le_prod₀ (fun i _ => sum_nonneg fun _ _ => hf i _)
      (fun i _ => (hs i).sum_le_tsum _ (fun n _ => hf i n))
  · intro a ha
    have ht : Tendsto (fun s : Finset ℤ => ∏ i, ∑ n ∈ s, f i n)
        atTop (𝓝 (∏ i, ∑' n, f i n)) :=
      tendsto_finsetProd _ fun i _ => (hs i).hasSum
    apply le_of_tendsto ht
    filter_upwards with s
    rw [← sum_prod_piFinset s f]
    exact ha (Set.mem_range_self _)

lemma summable_gaussian_int {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℤ => exp (-a * (n : ℝ)^2)) := by
  have h := Real.summable_exp_nat_mul_of_ge (neg_neg_of_pos ha)
    (f := fun n => (n : ℝ)^2) (fun n => by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n)
  rw [summable_int_iff_summable_nat_and_neg]
  simp only [Int.cast_natCast, Int.cast_neg, neg_sq]
  exact ⟨h, h⟩

def theta (a : ℝ) : ℝ := ∑' n : ℤ, exp (-π * a * (n : ℝ)^2)

lemma theta_scale {a c : ℝ} (ha : 0 < a) (hc : 1 ≤ c) :
    theta a ≤ c * theta (c^2 * a) := by
  have cp : 0 < c := by linarith
  have hp : 0 < c^2 * a := by positivity
  unfold theta
  rw [Real.tsum_exp_neg_mul_int_sq ha, Real.tsum_exp_neg_mul_int_sq hp,
      ← mul_assoc, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq cp.le]
  have he : c * (1 / (c * √a)) = 1 / √a := by field_simp
  rw [he]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h₁ := summable_gaussian_int (show 0 < π / a by positivity)
  have h₂ := summable_gaussian_int (show 0 < π / (c ^ 2 * a) by positivity)
  simp only [neg_div] at *
  apply h₁.tsum_le_tsum _ h₂
  intro n
  apply exp_monotone
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply neg_le_neg
  exact div_le_div_of_nonneg_left pi_pos.le ha
    (le_mul_of_one_le_left ha.le (one_le_pow₀ hc))

def form (w : E → ℝ) (x : V E) := ∑ e, w e * (x e : ℝ)^2

lemma form_nonneg {w : E → ℝ} (hw : ∀ e, 0 < w e) (x : V E) : 0 ≤ form w x :=
  sum_nonneg fun e _ => mul_nonneg (hw e).le (sq_nonneg _)

def gauss (w : E → ℝ) (t : ℝ) (x : V E) := exp (-π * t * form w x)

lemma gauss_pos (w : E → ℝ) (t : ℝ) (x : V E) : 0 < gauss w t x := exp_pos _

lemma hasSum_gauss {w : E → ℝ} (hw : ∀ e, 0 < w e) {t : ℝ} (ht : 0 < t) :
    HasSum (gauss w t) (∏ i, theta (t * w i)) := by
  let f (i : E) (n : ℤ) := exp (-π * (t * w i) * (n : ℝ)^2)
  have hs : ∀ i, Summable (f i) := by
    intro i
    unfold f
    rw [neg_mul]
    exact summable_gaussian_int (mul_pos pi_pos (mul_pos ht (hw i)))
  have he : gauss w t = fun x : V E => ∏ i, f i (x i) := by
    funext x
    unfold gauss form f
    rw [mul_sum, Real.exp_sum]
    exact prod_congr rfl fun i _ => by ring_nf
  rw [he]
  exact hasSum_pi (f := f) (fun i n => (exp_pos _).le) hs

lemma gauss_sum_scale {w : E → ℝ} (hw : ∀ e, 0 < w e) {t c : ℝ} (ht : 0 < t)
    (hc : 1 ≤ c) :
    (∑' x, gauss w t x) ≤ c^Fintype.card E * ∑' x, gauss w (c^2*t) x := by
  have cp : 0 < c := by linarith
  rw [(hasSum_gauss hw ht).tsum_eq, (hasSum_gauss hw (show 0 < c^2*t by positivity)).tsum_eq,
      ← card_univ, ← prod_const, ← prod_mul_distrib]
  apply prod_le_prod₀
  · intro i _
    exact tsum_nonneg fun _ => (exp_pos _).le
  · intro i _
    rw [mul_assoc]
    exact theta_scale (mul_pos ht (hw i)) hc

end MF.Lattice
