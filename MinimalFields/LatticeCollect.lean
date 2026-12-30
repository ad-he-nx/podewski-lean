module

public import MinimalFields.LatticePair

@[expose] public section

/-!
# Extracting a dense set with a single test

Adjacent pairs of labels contribute a constant fraction of the total mass.
Each label occurs at most twice. Summing and reversing the sums yields one
lattice point at which a positive proportion of the tests succeed.
-/

open Filter Topology Finset
noncomputable section
namespace MF.Lattice

variable {X : Type} [Nonempty X] {k : ℕ}

lemma chain_sum {T : ℝ} (hT : 0 ≤ T) {P : Fin k → ℝ} (hP : ∀ i, 0 ≤ P i)
    (hk : 2 ≤ k) (h : ∀ i j : Fin k, i.val + 1 = j.val → T ≤ 1024 * (P i + P j)) :
    (k : ℝ) * T ≤ 4096 * ∑ i, P i := by
  cases k with
  | zero => omega
  | succ n =>
    have hsum := sum_le_sum (s := univ) (fun i : Fin n => fun _ => h i.castSucc i.succ rfl)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum,
      sum_add_distrib] at hsum
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    rw [Nat.cast_succ]
    linarith only [hsum, Fin.sum_univ_succ P, Fin.sum_univ_castSucc P, hP 0, hP (Fin.last n),
      mul_le_mul_of_nonneg_right hn hT]

lemma collect {g : X → ℝ} (hg : ∀ x, 0 < g x) (hs : Summable g)
    (p : Fin k → X → Prop) (hk : 2 ≤ k)
    (h : ∀ i j : Fin k, i.val + 1 = j.val →
      total g ≤ 1024 * (mass g (p i) + mass g (p j))) :
    ∃ A : Finset (Fin k), k ≤ 4096 * A.card ∧ ∃ x, ∀ i ∈ A, p i x := by
  classical
  have hn := fun x => (hg x).le
  have hsum := chain_sum (total_nonneg hn) (P := fun i => mass g (p i))
    (fun i => mass_nonneg hn _) hk h
  let A (x : X) := univ.filter (fun i => p i x)
  suffices ∃ x, k ≤ 4096 * (A x).card by
    obtain ⟨x, hx⟩ := this
    exact ⟨A x, hx, x, fun _ hi => (mem_filter.mp hi).2⟩
  by_contra! hsmall
  let f (i : Fin k) := cut g (p i)
  have hf : ∀ i ∈ univ, Summable (f i) := fun i _ => cut_summable hs (p i)
  have lt (x : X) : 4096 * (∑ i, f i x) < (k : ℝ) * g x := by
    have he : ∑ i, f i x = ((A x).card : ℝ) * g x := by
      unfold A
      rw [card_filter, Nat.cast_sum, sum_mul]
      exact sum_congr rfl fun i _ => by by_cases hi : p i x <;> simp [f, cut, hi]
    rw [he, ← mul_assoc]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hsmall x) (hg x)
  obtain ⟨x⟩ := ‹Nonempty X›
  have hlt := ((summable_sum hf).mul_left 4096).tsum_lt_tsum
    (fun y => (lt y).le) (lt x) (hs.mul_left (k : ℝ))
  rw [tsum_mul_left, tsum_mul_left, Summable.tsum_finsetSum hf] at hlt
  exact not_lt_of_ge hsum hlt

end MF.Lattice
