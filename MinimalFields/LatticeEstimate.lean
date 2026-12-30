module

public import MinimalFields.LatticeMass

@[expose] public section

/-!
# Disagreement from two almost uniform quotient maps

Uniformity is only needed up to a factor of four. Splitting each cell of a joint
partition by the event gives a direct lower bound for the sum of the two
within-fiber disagreement probabilities.
-/

open Filter Topology Finset
noncomputable section
namespace MF.Lattice
open scoped Classical

variable {X I J : Type} [Fintype I] [Fintype J] {g : X → ℝ}

structure Regular (g : X → ℝ) (f : X → I) : Prop where
  lower : ∀ i, total g ≤ 4 * (Fintype.card I : ℝ) * mass g (fun x => f x = i)
  upper : ∀ i, (Fintype.card I : ℝ) * mass g (fun x => f x = i) ≤ 4 * total g

def signal (g : X → ℝ) (f : X → I) (p : X → Prop) :=
  mass (joint g) (fun x => collide f x ∧ p x.1 ∧ ¬ p x.2)

lemma collision_bound (hg : ∀ x, 0 ≤ g x) (hs : Summable g) {f : X → I}
    (hu : Regular g f) :
    (Fintype.card I : ℝ) * mass (joint g) (collide f) ≤ 4 * total g ^ 2 := by
  have he : mass (joint g) (collide f) =
      ∑ i, mass g (fun x => f x = i) * mass g (fun x => f x = i) := by
    simpa using collision_sum hs f (fun _ => True) (fun _ => True)
  rw [he, mul_sum]
  calc
    _ ≤ ∑ i, (4 * total g) * mass g (fun x => f x = i) := by
      apply sum_le_sum
      intro i _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hu.upper i) (mass_nonneg hg _)
    _ = _ := by rw [← mul_sum, mass_fibers hs]; ring

lemma signal_bound (hg : ∀ x, 0 ≤ g x) (hs : Summable g) (ht : 0 < total g)
    {f : X → I} {u : X → J} (hf : Regular g f) (hu : Regular g u)
    (hfu : Regular g (fun x => (f x, u x))) {p : X → Prop}
    (hp : mass g p = total g / 2) :
    total g ^ 2 ≤ 64 * ((Fintype.card I : ℝ) * signal g f p +
      (Fintype.card J : ℝ) * signal g u p) := by
  let T := total g
  let m := (Fintype.card I : ℝ)
  let n := (Fintype.card J : ℝ)
  let a := fun i => mass g (fun x => f x = i ∧ p x)
  let b := fun j => mass g (fun x => u x = j ∧ ¬ p x)
  let pos := fun i j => mass g (fun x => (f x = i ∧ u x = j) ∧ p x)
  let neg := fun i j => mass g (fun x => (f x = i ∧ u x = j) ∧ ¬ p x)
  have ha (i : I) : m * a i ≤ 4 * T :=
    le_trans (mul_le_mul_of_nonneg_left (mass_mono hg hs (fun _ h => h.1))
      (Nat.cast_nonneg _)) (hf.upper i)
  have hb (j : J) : n * b j ≤ 4 * T :=
    le_trans (mul_le_mul_of_nonneg_left (mass_mono hg hs (fun _ h => h.1))
      (Nat.cast_nonneg _)) (hu.upper j)
  have hcell (i : I) (j : J) :
      a i * b j * T ≤ 16 * T * (m * (a i * neg i j) + n * (pos i j * b j)) := by
    have hc : T ≤ 4 * (m * n) * (pos i j + neg i j) := by
      simpa only [Fintype.card_prod, Nat.cast_mul, Prod.mk.injEq, T, m, n, pos, neg,
        mass_split hs] using hfu.lower (i, j)
    have hpa : 0 ≤ a i := mass_nonneg hg _
    have hpb : 0 ≤ b j := mass_nonneg hg _
    have hpp : 0 ≤ pos i j := mass_nonneg hg _
    have hpn : 0 ≤ neg i j := mass_nonneg hg _
    have hm : 0 ≤ m := Nat.cast_nonneg _
    have hn : 0 ≤ n := Nat.cast_nonneg _
    linarith only [mul_le_mul_of_nonneg_left hc (mul_nonneg hpa hpb),
      mul_le_mul_of_nonneg_left (ha i) (show 0 ≤ n * pos i j * b j by positivity),
      mul_le_mul_of_nonneg_left (hb j) (show 0 ≤ m * a i * neg i j by positivity)]
  have hs₁ : ∑ i, ∑ j, a i * neg i j = signal g f p := by
    rw [signal, collision_sum hs f p (fun x => ¬p x)]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum]
    congr 1
    rw [← mass_partition hs u]
    refine sum_congr rfl fun j _ => ?_
    simp only [neg, and_assoc, and_left_comm]
  have hs₂ : ∑ i, ∑ j, pos i j * b j = signal g u p := by
    rw [sum_comm, signal, collision_sum hs u p (fun x => ¬p x)]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_mul]
    congr 1
    rw [← mass_partition hs f]
    simp only [pos, and_assoc]
  have hs₃ : ∑ i, ∑ j, a i * b j * T = T / 2 * (T / 2) * T := by
    have hpa : ∑ i, a i = T / 2 := (mass_partition hs f p).trans hp
    have hpb : ∑ j, b j = T / 2 := by
      rw [show (∑ j, b j) = mass g (fun x => ¬p x) from mass_partition hs u _]
      unfold T
      linarith [mass_compl hs p]
    simp only [← sum_mul, ← mul_sum, hpb, hpa]
  have hh := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => hcell i j))
  rw [hs₃] at hh
  have he : (∑ i, ∑ j, 16 * T * (m * (a i * neg i j) + n * (pos i j * b j))) =
      16 * T * (m * signal g f p + n * signal g u p) := by
    rw [← hs₁, ← hs₂]
    simp only [mul_sum, mul_add, sum_add_distrib]
  rw [he] at hh
  apply le_of_mul_le_mul_left _ ht
  change T * T ^ 2 ≤ T * (64 * (m * signal g f p + n * signal g u p))
  linarith

end MF.Lattice
