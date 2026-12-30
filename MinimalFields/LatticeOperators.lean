module

public import MinimalFields.LatticeBlock
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Integral square-root operators

Use a free lattice with one coordinate for each squarefree monomial in
`h i = (r i - 1) / 2`. For `a i = N - i`, the identity `h i ^ 2 + h i = a i`
gives an integral operator on the pair of coordinates indexed by `e` and
`insert i e`. Evaluation at the chosen roots need not be injective.

The weight of a monomial is the product of `a i` over its support. Relative
to weights `1, a i`, the two-by-two matrix of multiplication by `r i` is a
similarity with squared ratio `1 + 4 * a i`. This yields an exact identity
for the sum of the two quadratic forms used in the discrete Gaussian test.
-/

open Filter Topology Finset

noncomputable section
namespace MF.Lattice
namespace Operators

variable {k N : ℕ} {K : Type*} [Field K] [CharZero K]

private abbrev E (k : ℕ) := Finset (Fin k)

private def toggle (i : Fin k) (e : E k) : E k :=
  if i ∈ e then e.erase i else insert i e

private lemma involutive (i : Fin k) : Function.Involutive (toggle i) := by
  intro e
  by_cases h : i ∈ e
  · simp [toggle, h, insert_erase h]
  · simp [toggle, h, erase_insert h]

/-- It suffices to check equality of sums on every two-coordinate block. -/
private lemma pair_sum (i : Fin k) (f g : E k → K)
    (h : ∀ e, i ∉ e → f e + f (insert i e) = g e + g (insert i e)) :
    ∑ e, f e = ∑ e, g e := by
  have reindex (u : E k → K) : ∑ e, u (toggle i e) = ∑ e, u e :=
    Equiv.sum_comp ((involutive i).toPerm _) u
  have pair (e : E k) : f e + f (toggle i e) = g e + g (toggle i e) := by
    by_cases he : i ∈ e
    · rw [add_comm, add_comm (g e), toggle, ite_eq_left he]
      simpa only [insert_erase he] using h (e.erase i) (notMem_erase i e)
    · simpa only [toggle, ite_eq_right he] using h e he
  have eq := sum_congr (s₁ := univ) rfl fun e _ => pair e
  rw [sum_add_distrib, sum_add_distrib, reindex, reindex, ← two_mul, ← two_mul] at eq
  exact mul_left_cancel₀ two_ne_zero eq

private def op (N : ℕ) (i : Fin k) : V (E k) →+ V (E k) where
  toFun x e := if i ∈ e then x (e.erase i) - x e else ((N : ℤ) - i.val) * x (insert i e)
  map_zero' := by ext; simp
  map_add' x y := by
    funext e
    simp only [Pi.add_apply]
    split <;> ring

private lemma op_low (i : Fin k) (x : V (E k)) {e : E k} (he : i ∉ e) :
    op N i x e = ((N : ℤ) - i.val) * x (insert i e) := by
  simp [op, he]

private lemma op_high (i : Fin k) (x : V (E k)) {e : E k} (he : i ∉ e) :
    op N i x (insert i e) = x e - x (insert i e) := by
  simp [op, erase_insert he]

private lemma op_sq (N : ℕ) (i : Fin k) (x : V (E k)) :
    op N i (op N i x) + op N i x = ((N : ℤ) - i.val) • x := by
  funext e
  simp only [Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, Int.cast_id]
  by_cases he : i ∈ e
  · have hh := notMem_erase i e
    rw [← insert_erase he]
    rw [op_high i _ hh, op_low i _ hh, op_high i _ hh, insert_erase he]
    ring
  · rw [op_low i _ he, op_high i _ he, op_low i _ he]
    ring

private def eval (h : Fin k → K) : V (E k) →+ K where
  toFun x := ∑ e, (∏ i ∈ e, h i) * (x e : K)
  map_zero' := by simp
  map_add' x y := by simp [mul_add, sum_add_distrib]

private lemma eval_infinite (h : Fin k → K) : (Set.range (eval h)).Infinite := by
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective (Nat.cast_injective (R := K)))
  rintro _ ⟨n, rfl⟩
  refine ⟨fun e => if e = ∅ then (n : ℤ) else 0, ?_⟩
  simp [eval, mul_ite]

private lemma eval_op (h : Fin k → K) (i : Fin k) (x : V (E k))
    (hi : h i ^ 2 + h i = (N : K) - i.val) : eval h (op N i x) = h i * eval h x := by
  change ∑ e, (∏ j ∈ e, h j) * (op N i x e : K) = h i * ∑ e, (∏ j ∈ e, h j) * (x e : K)
  rw [mul_sum]
  apply pair_sum i
  intro e he
  rw [op_low i _ he, op_high i _ he, prod_insert he]
  push_cast
  rw [← hi]
  ring

private def weight (N : ℕ) (e : E k) : ℝ := ∏ i ∈ e, ((N : ℝ) - i.val)

private lemma weight_pos (hN : k ≤ N) (e : E k) : 0 < weight N e :=
  prod_pos fun i _ => sub_pos.mpr (Nat.cast_lt.mpr (lt_of_lt_of_le i.isLt hN))

private lemma energy (N : ℕ) (i : Fin k) (z v : V (E k)) :
    form (weight N) (z + v + op N i v) + form (weight N) (z - op N i v) =
    form (weight N) (z + v) + form (weight N) z + 2 * ((N : ℝ) - i.val) * form (weight N) v := by
  unfold form
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply pair_sum i
  intro e he
  simp only [weight, prod_insert he, Pi.add_apply, Pi.sub_apply, op_low i _ he, op_high i _ he]
  push_cast
  ring

private lemma compare {c : ℝ} (hc : 1 < c) (hN : k ≤ N) (hbig : c * k / (c - 1) ≤ N)
    (i j : Fin k) (z v : V (E k)) :
    form (weight N) (z + v + op N i v) + form (weight N) (z - op N i v) ≤
    c * (form (weight N) (z + v + op N j v) + form (weight N) (z - op N j v)) := by
  have hj : (j.val : ℝ) ≤ k := Nat.cast_le.mpr j.isLt.le
  have hbound := (div_le_iff₀ (sub_pos.mpr hc)).mp hbig
  have hai : 2 * ((N : ℝ) - i.val) ≤ c * (2 * ((N : ℝ) - j.val)) := by
    have hcj := mul_le_mul_of_nonneg_left hj (zero_le_one.trans hc.le)
    have hi : (0 : ℝ) ≤ i.val := by positivity
    linarith
  rw [energy, energy, mul_add, ← mul_assoc c]
  exact add_le_add (le_mul_of_one_le_left (add_nonneg
    (form_nonneg (weight_pos hN) _) (form_nonneg (weight_pos hN) _)) hc.le)
    (mul_le_mul_of_nonneg_right hai (form_nonneg (weight_pos hN) _))

private lemma small_constant (d : ℕ) : ∃ c : ℝ, 1 < c ∧ c ^ d ≤ 2 := by
  have ht : Tendsto (fun c : ℝ => c ^ d) (𝓝[>] 1) (𝓝 1) := by
    simpa only [one_pow] using (continuousAt_pow (1 : ℝ) d).continuousWithinAt
      (s := Set.Ioi (1 : ℝ)) |>.tendsto
  have h1 : ∀ᶠ c : ℝ in 𝓝[>] 1, 1 < c := self_mem_nhdsWithin
  obtain ⟨c, hc, hcd⟩ := (h1.and (ht.eventually (gt_mem_nhds one_lt_two))).exists
  exact ⟨c, hc, hcd.le⟩

end Operators

open Operators

/-- Construct the free lattice model for all sufficiently large base parameters. -/
theorem makeBlock {K : Type*} [Field K] [CharZero K]
    (hpow : ∀ x : K, ∃ y : K, y ^ 2 = x) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∃ E : Type, ∃ _ : Fintype E, Nonempty (Block K k N E) := by
  obtain ⟨c, hc, hcs⟩ := small_constant (Fintype.card (E k))
  obtain ⟨M, hM⟩ := exists_nat_gt (c * k / (c - 1))
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop M] with N hk hN
  choose r hr using fun i : Fin k => hpow (4 * (N : K) + 1 - 4 * (i.val : K))
  let h (i : Fin k) := (r i - 1) / 2
  have hh (i : Fin k) : h i ^ 2 + h i = (N : K) - i.val := by
    unfold h
    linear_combination (hr i) / 4
  have hev (i : Fin k) (x : V (E k)) : 2 * eval h (op N i x) + eval h x = r i * eval h x := by
    rw [eval_op h i x (hh i)]
    unfold h
    ring
  exact ⟨E k, inferInstance, ⟨{
    w := weight N
    hw := weight_pos hk
    H := op N
    Hsq := op_sq N
    ev := eval h
    he := eval_infinite h
    r := r
    rsq := hr
    hev := hev
    c := c
    hc := hc
    hcsmall := hcs
    hcomp := compare hc hk (hM.le.trans (Nat.cast_le.mpr hN))
  }⟩⟩

end MF.Lattice
