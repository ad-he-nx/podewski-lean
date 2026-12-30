module

public import MinimalFields.LatticeBlock
public import MinimalFields.LatticeMass

@[expose] public section

/-!
# The integral residue maps

For the lattice operator Hᵢ with Hᵢ² + Hᵢ = (N − i) id, put Rᵢ = 2Hᵢ + id.
The identity Rᵢ² = (4(N − i)+1) id gives both injectivity and finite cokernel.
Consecutive scalars satisfy an explicit Bézout identity. Finally the two tests
on a square-root fibre parameterize precisely the pairs in a common coset.
-/

noncomputable section
namespace MF.Lattice.Block

universe u

variable {K : Type u} [Field K] {k N : ℕ} {E : Type} [Fintype E]
variable (D : Block K k N E)

def R (i : Fin k) : V E →+ V E := (2 : ℤ) • D.H i + AddMonoidHom.id _

lemma R_apply (i : Fin k) (v : V E) : D.R i v = (2 : ℤ) • D.H i v + v := rfl

def factor (N : ℕ) (i : Fin k) : ℤ := 4 * ((N : ℤ) - i.val) + 1

lemma factor_ne_zero (N : ℕ) (i : Fin k) : factor N i ≠ 0 := by
  unfold factor
  omega

lemma R_sq (i : Fin k) (v : V E) :
    D.R i (D.R i v) = (4 * ((N : ℤ) - i.val) + 1) • v := by
  simp only [R_apply, map_add, map_zsmul]
  rw [add_smul, one_smul, mul_smul, ← D.Hsq i v]
  abel

lemma R_inj (i : Fin k) : Function.Injective (D.R i) := by
  intro x y he
  apply smul_right_injective (V E) (factor_ne_zero N i)
  simp only [factor]
  rw [← D.R_sq, ← D.R_sq, he]

def Q (i : Fin k) := V E ⧸ (D.R i).range

instance (i : Fin k) : AddCommGroup (D.Q i) :=
  inferInstanceAs (AddCommGroup (V E ⧸ (D.R i).range))

def res (i : Fin k) : V E →+ D.Q i := QuotientAddGroup.mk' _

lemma res_surj (i : Fin k) : Function.Surjective (D.res i) :=
  QuotientAddGroup.mk'_surjective _

lemma res_eq (i : Fin k) (x y : V E) :
    D.res i x = D.res i y ↔ ∃ v, D.R i v = x - y :=
  QuotientAddGroup.eq_iff_sub_mem.trans AddMonoidHom.mem_range

lemma res_factor (i : Fin k) (v : V E) :
    D.res i (factor N i • v) = 0 := by
  rw [← map_zero (D.res i), D.res_eq, sub_zero]
  exact ⟨D.R i v, D.R_sq i v⟩

/-- Coordinatewise reduction modulo the odd scalar gives a finite set of
representatives, even when the scalar is negative. -/
instance (i : Fin k) : Fintype (D.Q i) := by
  classical
  let m := factor N i
  have hm : m ≠ 0 := factor_ne_zero N i
  let rep (x : E → Fin m.natAbs) : V E := fun e => (x e).val
  apply Fintype.ofSurjective (fun x => D.res i (rep x))
  intro q
  obtain ⟨x, rfl⟩ := D.res_surj i q
  let t (e : E) : Fin m.natAbs :=
    ⟨(x e % m).toNat, (Int.toNat_lt (Int.emod_nonneg _ hm)).mpr (Int.emod_lt _ hm)⟩
  let y (e : E) := x e / m
  have h : rep t + m • y = x := by
    funext e
    simp only [Pi.add_apply, rep, t, y, zsmul_eq_mul,
      Int.toNat_of_nonneg (Int.emod_nonneg _ hm)]
    exact Int.emod_add_mul_ediv _ _
  refine ⟨t, ?_⟩
  change D.res i (rep t) = D.res i x
  rw [← h, map_add, D.res_factor, add_zero]

lemma res_pair (i j : Fin k) (h : i.val + 1 = j.val) :
    Function.Surjective ((D.res i).prod (D.res j)) := by
  rintro ⟨q, r⟩
  obtain ⟨x, rfl⟩ := D.res_surj i q
  obtain ⟨y, rfl⟩ := D.res_surj j r
  let p := (N : ℤ) - i.val
  have bez : factor N i * (1 - p) + factor N j * p = 1 := by
    unfold factor p
    rw [← h, Nat.cast_add, Nat.cast_one]
    ring
  have hz : x + factor N i • ((1 - p) • (y - x)) =
      y - factor N j • (p • (y - x)) := by
    rw [← mul_smul, ← mul_smul, eq_sub_iff_add_eq, add_assoc,
      ← add_smul, bez, one_smul, add_sub_cancel]
  refine ⟨x + factor N i • ((1 - p) • (y - x)), Prod.ext ?_ ?_⟩
  · change D.res i (_ + _) = D.res i x
    rw [map_add, D.res_factor, add_zero]
  · change D.res j (_ + _) = D.res j y
    rw [hz, map_sub, D.res_factor, sub_zero]

def pair (i : Fin k) (z : V E × V E) : V E × V E :=
  (z.1 + z.2 + D.H i z.2, z.1 - D.H i z.2)

lemma pair_diff (i : Fin k) (z : V E × V E) :
    (D.pair i z).1 - (D.pair i z).2 = D.R i z.2 := by
  simp only [pair, R_apply]
  abel

lemma pair_inj (i : Fin k) : Function.Injective (D.pair i) := by
  rintro ⟨z, v⟩ ⟨z', v'⟩ he
  have hv : v = v' := by
    apply D.R_inj i
    exact (D.pair_diff i (z, v)).symm.trans (he ▸ D.pair_diff i (z', v'))
  subst v'
  have hs : z - D.H i v = z' - D.H i v := congrArg Prod.snd he
  exact Prod.ext (sub_left_inj.mp hs) rfl

lemma pair_range (i : Fin k) :
    Set.range (D.pair i) = {x | collide (D.res i) x} := by
  ext x
  change (∃ z, D.pair i z = x) ↔ D.res i x.1 = D.res i x.2
  rw [D.res_eq]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z.2, (D.pair_diff i z).symm⟩
  · rintro ⟨v, hv⟩
    refine ⟨(x.2 + D.H i v, v), Prod.ext ?_ ?_⟩
    · change x.2 + D.H i v + v + D.H i v = x.1
      rw [R_apply] at hv
      calc
        _ = ((2 : ℤ) • D.H i v + v) + x.2 := by abel
        _ = _ := by rw [hv, sub_add_cancel]
    · exact add_sub_cancel_right _ _

end MF.Lattice.Block
