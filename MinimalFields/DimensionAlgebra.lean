module

public import MinimalFields.Dimension
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# From commutation to algebraic closure

For a finite extension of degree n + 2, the middle n + 1 coefficients of a monic
polynomial witness a relation between its elements and shorter tuples.
The branch off the scalar line is total by Cayley–Hamilton. Its fibres are finite
since each nonconstant polynomial has cofinite image in the minimal field.
The verified dimension obstruction then forces every finite extension to be trivial.
-/

open Filter Polynomial Module

namespace MF.Dimension

universe u

variable {K E : Type u} [Field K] [Field E] [Algebra K E]
variable {m n : ℕ} {ι : Type}

/-- Middle coefficients of a monic polynomial. -/
noncomputable def middle (y : Fin m → K) : K[X] :=
  X ^ (m+1) + ∑ i : Fin m, C (y i) * X ^ (i.val+1)

theorem middle_nonconstant (y : Fin m → K) : (middle y).natDegree ≠ 0 := by
  have he : (middle y).coeff (m+1) = 1 := by
    rw [middle, coeff_add, coeff_X_pow_self, finsetSum_coeff, Finset.sum_eq_zero, add_zero]
    intro i _
    rw [coeff_C_mul_X_pow, ite_eq_right]
    omega
  intro h
  have hz := coeff_eq_zero_of_natDegree_lt (p := middle y)
    (show (middle y).natDegree < m+1 by omega)
  exact one_ne_zero (he.symm.trans hz)

theorem middle_repr {p : K[X]} (hp : p.Monic) (hh : p.natDegree = m+1) :
    ∃ (y : Fin m → K) (c : K), p = middle y - C c := by
  refine ⟨fun i => p.coeff (i.val+1), -p.coeff 0, ?_⟩
  have h := hp.as_sum
  rw [hh, Finset.sum_range_succ', ← Fin.sum_univ_eq_sum_range] at h
  simpa only [middle, pow_zero, mul_one, ← add_assoc, map_neg, sub_neg_eq_add] using h

/-- Each multiplication map has its characteristic polynomial as an annihilator,
and a root in the base field would make the multiplying element a scalar. -/
theorem annihilator [FiniteDimensional K E] (hn : finrank K E = m+1) (x : E)
    (hx : x ∉ Set.range (algebraMap K E)) :
    ∃ (y : Fin m → K) (c : K),
      (¬ ∃ t, (middle y).eval t = c) ∧ aeval x (middle y) = algebraMap K E c := by
  let f := Algebra.lmul K E x
  obtain ⟨y, c, hp⟩ := middle_repr f.charpoly_monic (f.charpoly_natDegree.trans hn)
  refine ⟨y, c, ?_, ?_⟩
  · rintro ⟨t, ht⟩
    have hr : f.charpoly.IsRoot t := by
      rw [IsRoot, hp, eval_sub, eval_C, ht, sub_self]
    obtain ⟨v, hv⟩ := ((End.hasEigenvalue_iff_isRoot_charpoly f t).mpr hr).exists_hasEigenvector
    apply hx
    refine ⟨t, mul_right_cancel₀ hv.2 ?_⟩
    simpa [f, Algebra.smul_def] using hv.apply_eq_smul.symm
  · have H : aeval x f.charpoly = 0 := Algebra.aeval_self_charpoly_lmul x
    rwa [hp, map_sub, aeval_C, sub_eq_zero] at H

/-- The extra scalar branch gives a total relation for *any* choice of basis.
No choice of a polynomial as a definable function is needed. -/
def compression (b : Basis (Fin (n+2)) K E)
    (x : Fin (n+2) → K) (y : Fin (n+1) → K) : Prop :=
  b.equivFun.symm x = algebraMap K E (y 0) ∨ ∃ c : K,
    (¬ ∃ t, (middle y).eval t = c) ∧
      aeval (b.equivFun.symm x) (middle y) = algebraMap K E c

theorem compression_total [FiniteDimensional K E] (hn : finrank K E = n+2)
    (b : Basis (Fin (n+2)) K E) (x : Fin (n+2) → K) :
    ∃ y, compression b x y := by
  by_cases hx : b.equivFun.symm x ∈ Set.range (algebraMap K E)
  · obtain ⟨t, ht⟩ := hx
    exact ⟨fun _ => t, Or.inl ht.symm⟩
  · obtain ⟨y, hy⟩ := annihilator hn (b.equivFun.symm x) hx
    exact ⟨y, Or.inr hy⟩

theorem df_sum {α : Type} [Fintype α] {f : (ι → K) → α → K}
    (h : ∀ i, DF (fun v => f v i)) : DF (fun v => ∑ i, f v i) := by
  classical
  suffices ∀ s : Finset α, DF (fun v => ∑ i ∈ s, f v i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (DF.const (ι := ι) (0 : K))
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

/-- All base-field linear functionals on the extension give definable
functions. This lets us verify multiplication by expanding just the left
factor in a basis. -/
def Coordinates (f : (ι → K) → E) : Prop :=
  ∀ l : E →ₗ[K] K, DF (fun v => l (f v))

variable {f g : (ι → K) → E}

theorem Coordinates.const (x : E) : Coordinates (fun _ : ι → K => x) :=
  fun l => DF.const (l x)

theorem Coordinates.scalar {c : (ι → K) → K} (hc : DF c) :
    Coordinates (fun v => algebraMap K E (c v)) := by
  intro l
  have he (v) : l (algebraMap K E (c v)) = c v * l 1 := by
    simpa [Algebra.smul_def] using l.map_smul (c v) (1 : E)
  simp_rw [he]
  exact hc.mul (DF.const _)

theorem Coordinates.decode (b : Basis (Fin m) K E)
    {x : (ι → K) → Fin m → K} (hx : Vec x) :
    Coordinates (fun v => b.equivFun.symm (x v)) := by
  intro l
  simp only [Basis.equivFun_symm_apply, map_sum, map_smul, smul_eq_mul]
  exact df_sum (fun i => (hx i).mul (DF.const _))

theorem Coordinates.add (hf : Coordinates f) (hg : Coordinates g) :
    Coordinates (fun v => f v + g v) := by
  intro l
  simp only [map_add]
  exact (hf l).add (hg l)

theorem Coordinates.mul (hf : Coordinates f) (hg : Coordinates g) (b : Basis (Fin m) K E) :
    Coordinates (fun v => f v * g v) := by
  intro l
  have he (v) : l (f v * g v) = ∑ i, b.coord i (f v) * l (b i * g v) := by
    conv_lhs => rw [← b.sum_repr (f v)]
    rw [Finset.sum_mul, map_sum]
    simp only [smul_mul_assoc, map_smul, Basis.coord_apply, smul_eq_mul]
  simp_rw [he]
  exact df_sum (fun i =>
    (hf (b.coord i)).mul (hg (l.comp (LinearMap.mulLeft K (b i)))))

theorem Coordinates.pow (hf : Coordinates f) (b : Basis (Fin m) K E) (d : ℕ) :
    Coordinates (fun v => f v ^ d) := by
  induction d with
  | zero => simp only [pow_zero]; exact .const _
  | succ d ih =>
    simp only [pow_succ]
    exact ih.mul hf b

theorem Coordinates.sum {α : Type} [Fintype α] {h : (ι → K) → α → E}
    (hh : ∀ i, Coordinates (fun v => h v i)) :
    Coordinates (fun v => ∑ i, h v i) := by
  intro l
  simp only [map_sum]
  exact df_sum (fun i => hh i l)

theorem Coordinates.eq (hf : Coordinates f) (hg : Coordinates g) (b : Basis (Fin m) K E) :
    D (fun v => f v = g v) := by
  have he (v) : f v = g v ↔ ∀ i, b.coord i (f v) = b.coord i (g v) := by
    refine ⟨fun h i => congrArg (b.coord i) h, fun h => b.equivFun.injective ?_⟩
    exact funext h
  simp_rw [he]
  exact D.iAll (fun i => (hf (b.coord i)).eq (hg (b.coord i)))

theorem df_middle {y : (ι → K) → Fin m → K} (hy : Vec y)
    {x : (ι → K) → K} (hx : DF x) :
    DF (fun v => (middle (y v)).eval (x v)) := by
  simp only [middle, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
  exact (hx.pow _).add (df_sum fun i => (hy i).mul (hx.pow _))

theorem Coordinates.middle_eval {y : (ι → K) → Fin m → K} (hy : Vec y)
    (hf : Coordinates f) (b : Basis (Fin n) K E) :
    Coordinates (fun v => aeval (f v) (middle (y v))) := by
  simp only [middle, map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C]
  exact (hf.pow b _).add (Coordinates.sum fun i =>
    (Coordinates.scalar (hy i)).mul (hf.pow b _) b)

theorem compression_definable (b : Basis (Fin (n+2)) K E) :
    Relation (compression b) := by
  intro ι _ x y hx hy
  unfold compression
  apply D.or
  · exact (Coordinates.decode b hx).eq (Coordinates.scalar (hy 0)) b
  apply D.ex
  apply D.and
  · apply D.not
    apply D.ex
    exact (df_middle (vec_comp hy (Sum.inl ∘ Sum.inl)) (DF.proj (Sum.inr ()))).eq
      (DF.proj (Sum.inl (Sum.inr ())))
  · exact (Coordinates.middle_eval (vec_comp hy Sum.inl)
      (Coordinates.decode b (vec_comp hx Sum.inl)) b).eq
        (Coordinates.scalar (DF.proj (Sum.inr ()))) b

variable [Infinite K]

theorem finite_misses (hm : Minimal K) (y : Fin m → K) :
    {c | ¬ ∃ t, (middle y).eval t = c}.Finite := by
  apply eventually_cofinite.mp
  have hd : D1 (fun c => ∃ t, (middle y).eval t = c) := by
    unfold D1
    apply D.ex
    exact (df_middle (fun i => DF.const (y i)) (DF.proj (Sum.inr ()))).eq
      (DF.proj (Sum.inl ()))
  apply hm.eventually_of_frequently hd
  have := (middle y).tendstoCofinite_of_natDegree_ne_zero (middle_nonconstant y)
  intro h
  obtain ⟨t, ht⟩ := ((TendstoCofinite.tendsto_cofinite (middle y).eval).eventually h).exists
  exact ht ⟨t, rfl⟩

theorem compression_finite (hm : Minimal K) (b : Basis (Fin (n+2)) K E)
    (y : Fin (n+1) → K) : {x | compression b x y}.Finite := by
  let S := {c | ¬ ∃ t, (middle y).eval t = c}
  let T := {algebraMap K E (y 0)} ∪ ⋃ c ∈ S, (middle y - C c).rootSet E
  have ht : T.Finite := (Set.finite_singleton _).union
    ((finite_misses hm y).biUnion fun c _ => rootSet_finite _ E)
  apply (ht.preimage b.equivFun.symm.injective.injOn).subset
  rintro x (hx | ⟨c, hc, hx⟩)
  · exact Or.inl hx
  · apply Or.inr
    refine Set.mem_iUnion₂.mpr ⟨c, hc, mem_rootSet.mpr ⟨?_, ?_⟩⟩
    · intro he
      apply middle_nonconstant y
      rw [sub_eq_zero.mp he, natDegree_C]
    · rw [map_sub, aeval_C, hx, sub_self]

theorem dimension_one (hm : Minimal K) (hc : Commutes K)
    (E : Type u) [Field E] [Algebra K E] [FiniteDimensional K E] : finrank K E = 1 := by
  have hp := finrank_pos (R := K) (M := E)
  match hn : finrank K E with
  | 0 => omega
  | 1 => rfl
  | n+2 =>
    let b := finBasisOfFinrankEq K E hn
    exact False.elim (no_compression hm hc (compression_definable b)
      (large_of_forall (compression_total hn b)) (compression_finite hm b))

end MF.Dimension

namespace MF

/-- A minimal infinite field in which cofinite quantifiers commute on all
binary definable relations with parameters is algebraically closed. -/
theorem isAlgClosed_of_commute {K : Type*} [Field K] [Infinite K]
    (hm : Minimal K) (hc : Dimension.Commutes K) : IsAlgClosed K :=
  IsAlgClosed.of_finiteDimensional_imp_finrank_eq_one K (Dimension.dimension_one hm hc)

end MF
