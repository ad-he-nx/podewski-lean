module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Interpolation by affine translates with Boolean coefficients

An xor-closed family of Boolean functions on a characteristic-zero field
containing the affine translates of one nonconstant function realizes every
finite truth table. There is no linear-algebra or compactness requirement on
the family in this lemma.

For the proof, a profile at label `a` is read at `x + (a - t) * z`. Differencing
the pair `(x,z)` in a suitable direction kills one unwanted profile and retains
a nonconstant profile at the target `t`. Halving a step with unequal endpoint
values ensures the latter property.
-/

open Filter

namespace MF.Rotation

variable {K : Type*} [Field K] [CharZero K]

private lemma differing_steps : ∀ a b c : Bool, a ≠ c → (a ^^ b) ≠ (b ^^ c) := by
  decide

private lemma isolate (H : (K → Bool) → Prop)
    (hx : ∀ g h, H g → H h → H (fun a => g a ^^ h a))
    (t : K) (s : Finset K) (ht : t ∉ s) (g : K → K → Bool)
    (hg : ∀ᶠ z in cofinite, ∀ x : K, H (fun a => g a (x + (a - t) * z)))
    (hn : ∃ x y, g t x ≠ g t y) :
    ∃ h, H h ∧ h t = true ∧ ∀ a, (a ∈ s ∨ ∀ u, g a u = false) → h a = false := by
  classical
  induction s using Finset.induction_on generalizing g with
  | empty =>
    obtain ⟨x, y, hxy⟩ := hn
    obtain ⟨z, hz⟩ := hg.exists
    have he : ∃ u, g t u = true := by
      cases htx : g t x with
      | true => exact ⟨x, htx⟩
      | false =>
        refine ⟨y, ?_⟩
        cases hty : g t y
        · exact (hxy (htx.trans hty.symm)).elim
        · rfl
    obtain ⟨u, hu⟩ := he
    refine ⟨_, hz u, by simpa using hu, fun a ha => ?_⟩
    exact (ha.resolve_left (Finset.notMem_empty _)) _
  | @insert b s _ ih =>
    obtain ⟨x, y, hxy⟩ := hn
    have hbt : b - t ≠ 0 := sub_ne_zero.mpr fun e => ht (e ▸ Finset.mem_insert_self _ _)
    let v := (y - x) / 2
    let d := -v / (b - t)
    let g' := fun a u => g a u ^^ g a (u + (v + (a - t) * d))
    have hg' : ∀ᶠ z in cofinite, ∀ w : K, H (fun a => g' a (w + (a - t) * z)) := by
      have hi : Function.Injective (fun z : K => z + d) := fun _ _ e => add_right_cancel e
      filter_upwards [hg, hi.tendsto_cofinite.eventually hg] with z hz hzd w
      have he : (fun a => g' a (w + (a - t) * z)) =
          (fun a => g a (w + (a - t) * z) ^^ g a (w + v + (a - t) * (z + d))) := by
        funext a
        dsimp only [g']
        rw [show w + (a - t) * z + (v + (a - t) * d) = w + v + (a - t) * (z + d) by ring]
      rw [he]
      exact hx _ _ (hz w) (hzd (w + v))
    have hn' : ∃ u w, g' t u ≠ g' t w := by
      refine ⟨x, x + v, ?_⟩
      have hv : x + v + v = y := by unfold v; ring
      simpa only [g', sub_self, zero_mul, add_zero, hv] using differing_steps _ (g t (x + v)) _ hxy
    obtain ⟨h, hh, hht, hfalse⟩ := ih (fun e => ht (Finset.mem_insert_of_mem e)) g' hg' hn'
    refine ⟨h, hh, hht, fun a ha => hfalse a ?_⟩
    rcases ha with ha | ha
    · rcases Finset.mem_insert.mp ha with rfl | ha
      · right
        intro u
        have hd : (a - t) * d = -v := by unfold d; field_simp
        simp [g', hd]
      · exact Or.inl ha
    · right
      intro u
      simp [g', ha]

/-- Boolean affine interpolation by successive differences. -/
theorem interpolate (H : (K → Bool) → Prop)
    (hx : ∀ g h, H g → H h → H (fun a => g a ^^ h a))
    (g : K → Bool) (hg : ∀ y z : K, z ≠ 0 → H (fun a => g (y + a * z)))
    (hn : g 0 ≠ g 1) {ι : Type*} [Finite ι] (a : ι → K) (ha : Function.Injective a)
    (q : ι → Bool) : ∃ h, H h ∧ ∀ i, h (a i) = q i := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∃ h, H h ∧ ∀ i ∈ s, h (a i) = q i by
    obtain ⟨h, hh, he⟩ := this Finset.univ
    exact ⟨h, hh, fun i => he i (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨_, hg 0 1 one_ne_zero, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨h, hh, he⟩ := ih
    by_cases hq : h (a i) = q i
    · exact ⟨h, hh, by simpa only [Finset.forall_mem_insert] using And.intro hq he⟩
    have hai : a i ∉ s.image a := by
      rintro hmem
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hmem
      exact hi (ha hji ▸ hj)
    have hsub : ∀ᶠ z in cofinite, ∀ x : K, H (fun b => g (x + (b - a i) * z)) := by
      filter_upwards [eventually_cofinite_ne 0] with z hz x
      have e : (fun b => g (x + (b - a i) * z)) = (fun b => g ((x - a i * z) + b * z)) := by
        funext b
        rw [show x + (b - a i) * z = (x - a i * z) + b * z by ring]
      rw [e]
      exact hg _ _ hz
    obtain ⟨k, hk, hki, hks⟩ := isolate H hx (a i) _ hai (fun _ => g) hsub ⟨0, 1, hn⟩
    refine ⟨_, hx h k hh hk, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [hki]
      exact (by decide : ∀ b c : Bool, b ≠ c → (b ^^ true) = c) _ _ hq
    · rw [hks _ (Or.inl (Finset.mem_image_of_mem a hj)), Bool.xor_false, he _ hj]

end MF.Rotation
