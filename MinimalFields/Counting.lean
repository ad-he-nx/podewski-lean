module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Recovering an exact interval by taking differences

For a fixed length n, take n widely separated blocks of r elements in the
increasing enumeration of a positive-density set A. For each small integer p,
translate block i by p i. There are more choices of p and one element from
each block than there are possible resulting tuples. A collision for p and q
gives the differences (q − p) i. Spacing keeps off-diagonal differences out of
any prescribed finite test set, simultaneously for all the possible q − p.
This uses only finite counting and no progression theorem.
-/

open Finset
namespace MF

private lemma spacing {N : ℕ} (e : Fin N ↪o ℕ) {i j : Fin N}
    (r : ℕ) (h : i.val + r ≤ j.val) : e i + r ≤ e j := by
  induction r generalizing j with
  | zero => exact e.monotone (show i ≤ j from h)
  | succ r ih =>
    let j' : Fin N := ⟨i.val + r, by omega⟩
    have h₁ := ih (j := j') (le_refl _)
    have h₂ := e.strictMono (show j' < j from h)
    omega

private lemma blocks {A : Finset ℕ} {n r : ℕ} (h : n * (2 * r) ≤ A.card) :
    ∃ f : Fin n → Fin r → ℕ, (∀ i j, f i j ∈ A) ∧ (∀ i, Function.Injective (f i)) ∧
      ∀ i j, i < j → ∀ u v, f i u + r < f j v := by
  let e := A.orderEmbOfFin (k := A.card) rfl
  let idx (i : Fin n) (u : Fin r) : Fin A.card :=
    ⟨i.val * (2 * r) + u.val, by
      have h' := Nat.mul_le_mul_right (2*r) i.isLt
      rw [Nat.succ_mul] at h'
      omega⟩
  refine ⟨fun i u => e (idx i u), fun i u => A.orderEmbOfFin_mem rfl _, ?_, ?_⟩
  · intro i u v huv
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val (e.injective huv)))
  · intro i j hij u v
    apply spacing e (r + 1)
    have h' := Nat.mul_le_mul_right (2 * r) (show i.val + 1 ≤ j.val from hij)
    rw [Nat.add_mul, one_mul] at h'
    dsimp [idx]
    omega

private lemma collide_blocks {n r m k L : ℕ} (hr : 0 < r)
    (hsize : 2 * k = 4 * L * r)
    (hm : (4 * L) ^ n < m) (hk : m * n ≤ k)
    (f : Fin n → Fin r → ℕ) (hf : ∀ i j, f i j < k)
    (hi : ∀ i, Function.Injective (f i)) :
    ∃ p q : Fin m, p ≠ q ∧ ∃ u v : Fin n → Fin r,
      ∀ i, f i (u i) + p.val * i.val = f i (v i) + q.val * i.val := by
  let code (x : Fin m × (Fin n → Fin r)) (i : Fin n) : Fin (2*k) :=
    ⟨f i (x.2 i) + x.1.val * i.val, by
      have h₁ := hf i (x.2 i)
      have h₂ := Nat.mul_le_mul x.1.isLt.le i.isLt.le
      omega⟩
  have hc : Fintype.card (Fin n → Fin (2*k)) <
      Fintype.card (Fin m × (Fin n → Fin r)) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    rw [hsize, mul_pow]
    exact Nat.mul_lt_mul_of_pos_right hm (pow_pos hr _)
  obtain ⟨⟨p,u⟩,⟨q,v⟩,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt code hc
  have hh (i : Fin n) : f i (u i) + p.val * i.val = f i (v i) + q.val * i.val :=
    congrArg Fin.val (congrFun he i)
  refine ⟨p, q, ?_, u, v, hh⟩
  rintro rfl
  exact hne (Prod.ext rfl (funext fun i => hi i (Nat.add_right_cancel (hh i))))

variable {K : Type*} [Field K] [CharZero K]

/-- Only finitely many natural numbers can occur as differences in the
forbidden list, including all possible scales of either sign. -/
private lemma bound_offsets {B : Set K} (hB : B.Finite) (m : ℕ) :
    ∃ R : ℕ, ∀ (p q : Fin m) (b : K), b ∈ B → ∀ u v : ℕ,
      (u : K) - v = ((q.val : K) - p.val) * b → u ≤ v + R := by
  let g : (Fin m × Fin m) × K → K :=
    fun z => ((z.1.2.val : K) - z.1.1.val) * z.2
  have hf := (Set.finite_univ.prod hB).image g
  have hj : Function.Injective (Nat.cast : ℕ → K) := Nat.cast_injective
  have hs := hf.preimage hj.injOn
  refine ⟨hs.toFinset.sup id, fun p q b hb u v huv => ?_⟩
  rcases le_total u v with h | h
  · omega
  have hmem : u - v ∈ hs.toFinset := by
    rw [Set.Finite.mem_toFinset, Set.mem_preimage, Nat.cast_sub h, huv]
    exact ⟨((p, q), b), ⟨Set.mem_univ _, hb⟩, rfl⟩
  have hle : u - v ≤ hs.toFinset.sup id := Finset.le_sup (f := id) hmem
  omega

/-- A fixed positive density suffices for exact coding on every finite B.
The scale d is nonzero and both sets of witnesses come from A. -/
theorem difference_interval (C n : ℕ) (hn : 0 < n) {B : Set K} (hB : B.Finite) :
    ∃ k : ℕ, k ≠ 0 ∧ ∀ A : Finset ℕ, A ⊆ range k → k ≤ C * A.card →
      ∃ (d : K) (U V : Finset ℕ), d ≠ 0 ∧ U ⊆ A ∧ V ⊆ A ∧
        ∀ b ∈ B, (∃ u ∈ U, ∃ v ∈ V, (u : K) - v = d * b) ↔
          ∃ i : Fin n, b = (i.val : K) := by
  let L := (C + 1) * n
  let m := (4 * L) ^ n + 1
  obtain ⟨R,hR⟩ := bound_offsets hB m
  let r := R + m * n + 1
  let k := (C + 1) * (n * (2 * r))
  have hr : 0 < r := Nat.succ_pos _
  have hsize : 2 * k = 4 * L * r := by unfold k L; ring
  have hk : m * n ≤ k := by
    have h₁ := Nat.mul_le_mul_right (2*r) hn
    have h₂ := Nat.mul_le_mul_right (n*(2*r)) (show 1 ≤ C + 1 by omega)
    unfold k
    omega
  refine ⟨k, by unfold k; positivity, fun A hA hcard => ?_⟩
  have ha : n * (2 * r) ≤ A.card :=
    Nat.le_of_mul_le_mul_left
      (hcard.trans (Nat.mul_le_mul_right _ (Nat.le_succ C))) (Nat.succ_pos C)
  obtain ⟨f,hf,hi,hsep⟩ := blocks ha
  obtain ⟨p,q,hpq,u,v,he⟩ :=
    collide_blocks hr hsize (Nat.lt_succ_self _) hk f
      (fun i j => mem_range.mp (hA (hf i j))) hi
  let d : K := (q.val : K) - p.val
  have hd : d ≠ 0 := sub_ne_zero.mpr fun h => hpq (Fin.ext (Nat.cast_injective h.symm))
  let a := fun i => f i (u i)
  let b := fun i => f i (v i)
  have heq (i : Fin n) : (a i : K) - b i = d * i.val := by
    have h₀ := congrArg (Nat.cast : ℕ → K) (he i)
    simp only [Nat.cast_add, Nat.cast_mul] at h₀
    unfold d
    rw [sub_mul, sub_eq_sub_iff_add_eq_add, add_comm _ (b i : K)]
    exact h₀
  refine ⟨d, univ.image a, univ.image b, hd, ?_, ?_, fun x hx => ⟨?_, ?_⟩⟩
  · exact image_subset_iff.mpr fun i _ => hf _ _
  · exact image_subset_iff.mpr fun i _ => hf _ _
  · rintro ⟨s,hs,t,ht,hst⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht
    have h₁ := hR p q x hx (a i) (b j) hst
    have h₂ := hR q p x hx (b j) (a i) (by
      rw [← neg_sub (a i : K), hst, ← neg_sub (q.val : K), neg_mul])
    rcases lt_trichotomy i j with hij | rfl | hij
    · have hlt : a i + r < b j := hsep i j hij _ _
      omega
    · exact ⟨i, mul_left_cancel₀ hd (hst.symm.trans (heq i))⟩
    · have hlt : b j + r < a i := hsep j i hij _ _
      omega
  · rintro ⟨i,rfl⟩
    exact ⟨_,mem_image_of_mem a (mem_univ i),_,mem_image_of_mem b (mem_univ i),heq i⟩

end MF
