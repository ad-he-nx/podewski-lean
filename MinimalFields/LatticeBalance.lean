module

public import MinimalFields.LatticeBlock
public import MinimalFields.LatticeShift
public import Mathlib.Analysis.Normed.Group.FunctionSeries

@[expose] public section

/-!
# Balancing the sampled test

The evaluation map from the free lattice may have a kernel. The inverse
image of a finite subset of the field can therefore be infinite. It has
arbitrarily many disjoint translates, since the evaluation image is infinite.
Eight translates and the two factors of two in the shift and scale estimates
suffice to push the relative mass below or equal to one half.
-/

open Filter Topology Finset

noncomputable section
namespace MF.Lattice

open scoped Classical

variable {K : Type*} [Field K] {k N : ℕ} {E : Type} [Fintype E]

private lemma shift_family (D : Block K k N E) (p : K → Prop)
    (hp : {x | p x}.Finite) (m : ℕ) :
    ∃ S : Finset (V E), S.card = m ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ x : V E, p (D.ev (x - a)) → p (D.ev (x - b)) → a = b := by
  induction m with
  | zero => exact ⟨∅, by simp⟩
  | succ m ih =>
    obtain ⟨S, hcard, hsep⟩ := ih
    let P := {x | p x}
    let : Finite P := hp
    let bad := Set.range fun u : S × P × P => D.ev u.1.val + u.2.1.val - u.2.2.val
    have hf : (bad ∪ D.ev '' (S : Set (V E))).Finite :=
      (Set.finite_range _).union (S.finite_toSet.image D.ev)
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Set.not_subset.mp (fun h => D.he (hf.subset h))
    have haS : a ∉ S := fun h => ha (.inr ⟨a, h, rfl⟩)
    have hnew (b : V E) (hb : b ∈ S) (x : V E) (hx : p (D.ev (x - a)))
        (hy : p (D.ev (x - b))) : False := by
      apply ha
      left
      refine ⟨(⟨b, hb⟩, ⟨_, hy⟩, ⟨_, hx⟩), ?_⟩
      simp only [map_sub]
      ring
    refine ⟨insert a S, by rw [card_insert_of_notMem haS, hcard], ?_⟩
    intro b hb c hc x hx hy
    rcases mem_insert.mp hb with rfl | hb₁ <;> rcases mem_insert.mp hc with rfl | hc₁
    · rfl
    · exact (hnew c hc₁ x hx hy).elim
    · exact (hnew b hb₁ x hy hx).elim
    · exact hsep b hb₁ c hc₁ x hx hy

private lemma disjoint_mass {X : Type} {g : X → ℝ} (hg : ∀ x, 0 ≤ g x)
    (hs : Summable g) (S : Finset X) (p : X → X → Prop)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, ∀ x, p a x → p b x → a = b) :
    ∑ a ∈ S, mass g (p a) ≤ total g := by
  unfold mass total
  have hc : ∀ a ∈ S, Summable (cut g (p a)) := fun _ _ => cut_summable hs _
  rw [← Summable.tsum_finsetSum hc]
  apply (summable_sum hc).tsum_le_tsum _ hs
  intro x
  by_cases h : ∃ a ∈ S, p a x
  · obtain ⟨a, ha, hx⟩ := h
    rw [sum_eq_single_of_mem a ha]
    · exact cut_le hg _ _
    · intro b hb hne
      have hbx : ¬ p b x := fun hy => hne (hsep b hb a ha x hy hx)
      simp [cut, hbx]
  · push Not at h
    rw [sum_eq_zero (fun a ha => by simp [cut, h a ha])]
    exact hg x

private lemma small_mass (D : Block K k N E) (p : K → Prop)
    (hp : {x | p x}.Finite) {b : ℝ} (hb : 0 < b) :
    ∃ s ∈ Set.Ioo 0 b, mass (gauss D.w s) (fun x => p (D.ev x)) ≤ total (gauss D.w s) / 2 := by
  obtain ⟨S, hcard, hsep⟩ := shift_family D p hp 8
  let q := fun a x => p (D.ev (x - a))
  have hs : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ a ∈ S,
      mass (gauss D.w (D.c ^ 2 * t)) (fun x => p (D.ev x)) ≤ 2 * mass (gauss D.w t) (q a) := by
    refine (eventually_all_finset S).mpr fun a _ => ?_
    exact (mass_shift D.hw D.hc a).mono fun _ ht => ht _ (q a) (by simp [q])
  have hc : 0 < D.c := zero_lt_one.trans D.hc
  have hsmall : 0 < b / D.c ^ 2 := by positivity
  obtain ⟨t, hshift, ht, htb⟩ := (hs.and (Ioo_mem_nhdsGT hsmall)).exists
  have hl := sum_le_sum (s := S) (fun a ha => hshift a ha)
  rw [sum_const, hcard, nsmul_eq_mul, ← mul_sum] at hl
  have hu := disjoint_mass (fun _ => (gauss_pos _ _ _).le) (gauss_summable D.hw ht) S q hsep
  have ht' := gauss_scale D.hw D.hc D.hcsmall ht
  refine ⟨D.c ^ 2 * t, ⟨by positivity, ?_⟩, ?_⟩
  · rw [mul_comm]
    exact (lt_div_iff₀ (by positivity : 0 < D.c ^ 2)).mp htb
  · norm_num at hl
    linarith

private lemma large_mass (D : Block K k N E) {ι : Type*} (B : ι → K → Prop)
    (hcof : ∀ s : Finset K, ∃ c, ∀ x ∈ s, B c x) {b : ℝ} (hb : 0 < b) :
    ∃ c, total (gauss D.w b) / 2 ≤ mass (gauss D.w b) (fun x => B c (D.ev x)) := by
  let g := gauss D.w b
  have hs : Summable g := gauss_summable D.hw hb
  have ht : 0 < total g := gauss_total_pos D.hw hb
  have hm : total g / 2 < ∑' x, g x := half_lt_self ht
  obtain ⟨s, hsum⟩ := (hs.hasSum.eventually (lt_mem_nhds hm)).exists
  obtain ⟨c, hc⟩ := hcof (s.image D.ev)
  let p := fun x => B c (D.ev x)
  refine ⟨c, hsum.le.trans ?_⟩
  have he : ∑ x ∈ s, g x = ∑ x ∈ s, cut g p x := by
    refine sum_congr rfl fun x hx => ?_
    have hp : p x := hc _ (mem_image_of_mem _ hx)
    simp [cut, hp]
  rw [he]
  exact (cut_summable hs p).sum_le_tsum s (fun _ _ =>
    cut_nonneg (fun _ => (gauss_pos _ _ _).le) p _)

private lemma continuous_mass {w : E → ℝ} (hw : ∀ e, 0 < w e)
    (p : V E → Prop) {s b : ℝ} (hs : 0 < s) :
    ContinuousOn (fun t => mass (gauss w t) p) (Set.Icc s b) := by
  refine continuousOn_tsum (f := fun x t => cut (gauss w t) p x) ?_ (gauss_summable hw hs) ?_
  · intro x
    by_cases h : p x
    · simp only [cut, ite_eq_left h, gauss]
      fun_prop
    · simp only [cut, ite_eq_right h]
      exact continuousOn_const
  · intro x t ht
    rw [Real.norm_of_nonneg (cut_nonneg (fun x => (gauss_pos w t x).le) p x)]
    refine (cut_le (fun x => (gauss_pos w t x).le) p x).trans ?_
    apply Real.exp_monotone
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonpos_left ht.1 (neg_nonpos.mpr Real.pi_pos.le)) (form_nonneg hw x)

/-- A finite field fibre can be chosen to bisect Gaussian mass at arbitrarily
small positive inverse variance. -/
theorem Block.balance (D : Block K k N E) {ι : Type*} (B : ι → K → Prop)
    (hfin : ∀ c, {x | B c x}.Finite) (hcof : ∀ s : Finset K, ∃ c, ∀ x ∈ s, B c x) :
    ∃ᶠ t : ℝ in 𝓝[>] 0, ∃ c : ι, mass (gauss D.w t) (fun x => B c (D.ev x)) =
      total (gauss D.w t) / 2 := by
  refine (nhdsGT_basis _).frequently_iff.mpr fun ε hε => ?_
  obtain ⟨b, hb, hbε⟩ := exists_between hε
  obtain ⟨c, hc⟩ := large_mass D B hcof hb
  obtain ⟨s, ⟨hs, hsb⟩, hsm⟩ := small_mass D (B c) (hfin c) hb
  let p := fun x => B c (D.ev x)
  let F := fun t => mass (gauss D.w t) p - total (gauss D.w t) / 2
  have htot : ContinuousOn (fun t => total (gauss D.w t)) (Set.Icc s b) := by
    simpa only [mass, cut, ite_true, total] using
      (continuous_mass D.hw (fun _ => True) (b := b) hs)
  have hF : ContinuousOn F (Set.Icc s b) := (continuous_mass D.hw p hs).sub (htot.div_const 2)
  have hz : (0 : ℝ) ∈ Set.Icc (F s) (F b) := ⟨sub_nonpos.mpr hsm, sub_nonneg.mpr hc⟩
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hsb.le hF hz
  exact ⟨t, ⟨lt_of_lt_of_le hs ht.1, lt_of_le_of_lt ht.2 hbε⟩, c, sub_eq_zero.mp he⟩

end MF.Lattice
