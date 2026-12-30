module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite partitions of a discrete weighted set

All weights are left unnormalized. We will apply the partition lemmas to
quotients of a lattice by the images of two coprime multiplication operators.
-/

open Filter Topology Finset

noncomputable section
namespace MF.Lattice

open scoped Classical

variable {X I J : Type} {g : X → ℝ}

def cut (g : X → ℝ) (p : X → Prop) (x : X) := if p x then g x else 0
def mass (g : X → ℝ) (p : X → Prop) := ∑' x, cut g p x
def total (g : X → ℝ) := ∑' x, g x

lemma cut_nonneg (hg : ∀ x, 0 ≤ g x) (p : X → Prop) (x : X) : 0 ≤ cut g p x := by
  unfold cut
  split
  · exact hg _
  · exact le_rfl

lemma cut_le (hg : ∀ x, 0 ≤ g x) (p : X → Prop) (x : X) : cut g p x ≤ g x := by
  unfold cut
  split
  · exact le_rfl
  · exact hg _

lemma cut_summable (hs : Summable g) (p : X → Prop) : Summable (cut g p) := by
  exact hs.indicator {x | p x}

lemma mass_nonneg (hg : ∀ x, 0 ≤ g x) (p : X → Prop) : 0 ≤ mass g p :=
  tsum_nonneg (cut_nonneg hg p)

lemma total_nonneg (hg : ∀ x, 0 ≤ g x) : 0 ≤ total g := tsum_nonneg hg

lemma mass_mono (hg : ∀ x, 0 ≤ g x) (hs : Summable g) {p q : X → Prop}
    (h : ∀ x, p x → q x) : mass g p ≤ mass g q := by
  apply (cut_summable hs p).tsum_le_tsum _ (cut_summable hs q)
  intro x
  by_cases hx : p x
  · simp [cut, hx, h x hx]
  · simpa only [cut, ite_eq_right hx] using cut_nonneg hg q x

lemma mass_partition [Fintype I] (hs : Summable g) (f : X → I) (p : X → Prop) :
    ∑ i, mass g (fun x => f x = i ∧ p x) = mass g p := by
  unfold mass
  rw [← Summable.tsum_finsetSum (fun i _ => cut_summable hs _)]
  apply tsum_congr
  intro x
  by_cases hx : p x <;> simp [cut, hx, eq_comm]

lemma mass_fibers [Fintype I] (hs : Summable g) (f : X → I) :
    ∑ i, mass g (fun x => f x = i) = total g := by
  simpa [mass, cut, total] using mass_partition hs f (fun _ => True)

lemma mass_compl (hs : Summable g) (p : X → Prop) :
    mass g p + mass g (fun x => ¬p x) = total g := by
  unfold mass total
  rw [← (cut_summable hs _).tsum_add (cut_summable hs _)]
  exact tsum_congr fun x => by by_cases hx : p x <;> simp [cut, hx]

lemma mass_split (hs : Summable g) (q p : X → Prop) :
    mass g (fun x => q x ∧ p x) + mass g (fun x => q x ∧ ¬ p x) = mass g q := by
  unfold mass
  rw [← (cut_summable hs _).tsum_add (cut_summable hs _)]
  exact tsum_congr fun x => by by_cases hx : p x <;> simp [cut, hx]

def joint (g : X → ℝ) (x : X × X) := g x.1 * g x.2

lemma joint_summable (hs : Summable g) : Summable (joint g) :=
  summable_mul_of_summable_norm hs.norm hs.norm

lemma joint_mass (hs : Summable g) (p q : X → Prop) :
    mass (joint g) (fun x => p x.1 ∧ q x.2) = mass g p * mass g q := by
  unfold mass
  rw [tsum_mul_tsum_of_summable_norm (cut_summable hs p).norm (cut_summable hs q).norm]
  apply tsum_congr
  intro x
  by_cases hp : p x.1 <;> by_cases hq : q x.2 <;> simp [joint, cut, hp, hq]

def collide (f : X → I) (x : X × X) := f x.1 = f x.2

lemma collision_sum [Fintype I] (hs : Summable g) (f : X → I) (p q : X → Prop) :
    mass (joint g) (fun x => collide f x ∧ p x.1 ∧ q x.2) =
      ∑ i, mass g (fun x => f x = i ∧ p x) * mass g (fun x => f x = i ∧ q x) := by
  rw [← mass_partition (joint_summable hs) (fun x => f x.1)]
  refine sum_congr rfl fun i _ => ?_
  rw [← joint_mass hs]
  congr 1
  funext x
  unfold collide
  apply propext
  constructor
  · rintro ⟨h, e, hp, hq⟩
    exact ⟨⟨h, hp⟩, e.symm.trans h, hq⟩
  · rintro ⟨⟨h, hp⟩, e, hq⟩
    exact ⟨h, h.trans e.symm, hp, hq⟩

end MF.Lattice
