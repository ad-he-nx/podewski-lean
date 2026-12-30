module

public import MinimalFields.Expansion.Basic
public import MinimalFields.Expansion.Rotation
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-!
# Coding arbitrary subsets of the active labels

The parameter t is chosen outside a finite union of exceptional sets, one for
each truth table and sign pattern on a fixed finite fibre of B. The table
records the two values at opposite roots. This works inside K and requires
neither elementarity nor quantification over field automorphisms.
-/

open Filter Finset
namespace MF.Expansion

variable {K : Type*} [Field K] {ρ : Type*} [Finite ρ] {B : (ρ → K) → K → Prop}
variable {Λ : FirstOrder.Language} [Λ.Structure K] [RingOperations Λ K]

abbrev Test (ρ : Type*) := ρ ⊕ Fin 2

/-- An affine query of a fibre of B. -/
def test (B : (ρ → K) → K → Prop) (u : Test ρ → K) (y : K) : Prop :=
  B (fun i => u (.inl i)) (u (.inr 0) + u (.inr 1) * y)

private def table {ι : Type*} (B : (ρ → K) → K → Prop) (p q : ι → Prop) (r : ι → K) : Prop :=
  ∃ u : Test ρ → K, ∀ i, (test B u (r i) ↔ p i) ∧ (test B u (-r i) ↔ q i)

private lemma d_table {ι : Type*} [Finite ι] (hd : FamilyDef Λ B) (p q : ι → Prop) :
    D Λ (table B p q) := by
  unfold table test
  apply D.exVec
  apply D.iAll
  intro i
  apply D.and
  · exact (hd.comp (fun _ => DF.proj _) ((DF.proj _).add ((DF.proj _).mul (DF.proj _)))).iff
      (D.const (p i))
  · exact (hd.comp (fun _ => DF.proj _) ((DF.proj _).add ((DF.proj _).mul (DF.proj _).neg))).iff
      (D.const (q i))

/-- The parameter tuple contains a finite restricting fibre, the common
base point, and the two affine queries to compare. -/
abbrev Query (ρ : Type*) := (ρ ⊕ Unit) ⊕ Test ρ ⊕ Test ρ

def code (B : (ρ → K) → K → Prop) (u : Query ρ → K) (x : K) : Prop :=
  B (fun i => u (.inl (.inl i))) x ∧ ∃ y : K, y ^ 2 = u (.inl (.inr ())) - 4 * x ∧
    (test B (fun i => u (.inr (.inl i))) y ↔
      ¬test B (fun i => u (.inr (.inr i))) y)

theorem d_code {ι : Type*} [Finite ι] (hd : FamilyDef Λ B) {u : (ι → K) → Query ρ → K}
    {f : (ι → K) → K} (hu : ∀ i, DF Λ (fun x => u x i)) (hf : DF Λ f) :
    D Λ (fun x => code B (u x) (f x)) := by
  unfold code test
  refine (hd.comp (fun _ => hu _) hf).and ?_
  apply D.ex
  let g := fun x : ι ⊕ Unit → K => x ∘ Sum.inl
  have hg (i : ι) : DF Λ (fun x => g x i) := DF.proj _
  have h (i : Query ρ) := (hu i).comp g hg
  refine D.and (((DF.proj _).pow 2).eq ((h _).sub ((DF.const 4).mul (hf.comp g hg)))) ?_
  exact (hd.comp (fun _ => h _) ((h _).add ((h _).mul (DF.proj _)))).iff
    (hd.comp (fun _ => h _) ((h _).add ((h _).mul (DF.proj _)))).not

variable [CharZero K]
open scoped Classical

private lemma tables (hm : Minimal Λ K) (hd : FamilyDef Λ B) {ι : Type*} [Finite ι]
    (a : ι → K) (ha : Function.Injective a) :
    ∀ᶠ t : K in cofinite, ∀ p q h : ι → Prop, ∀ r : ι → K,
      (∀ i, r i ^ 2 = t - a i) → table B p q r →
      table B p q (fun i => if h i then -r i else r i) := by
  refine eventually_all.mpr fun p => eventually_all.mpr fun q => eventually_all.mpr fun h => ?_
  filter_upwards [eventually_rotation hm hm.squares a ha _ (d_table hd p q) h] with t ht r hr
  exact (ht r hr).mp

/-- Labels where the query distinguishes the two square roots. -/
def Active (B : (ρ → K) → K → Prop) (t : K) (u : Test ρ → K) (x : K) : Prop :=
  ∃ y : K, y ^ 2 = t - 4 * x ∧ (test B u y ↔ ¬test B u (-y))

omit [Finite ρ] [CharZero K] in
private lemma active_at {t x r : K} {u : Test ρ → K} (h : Active B t u x)
    (hr : r ^ 2 = t - 4 * x) : test B u r ↔ ¬ test B u (-r) := by
  obtain ⟨y,hy,h⟩ := h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hr.trans hy.symm) with rfl | e
  · exact h
  · rw [e, neg_neg]
    tauto

/-- For inputs in one fixed finite fibre the comparison formula can pick out
every desired collection of active labels, including the empty collection. -/
theorem coding_on (hm : Minimal Λ K) (hB : CofinalFamily Λ B) (c : ρ → K) :
    ∀ᶠ t : K in cofinite, ∀ (u : Test ρ → K) (S : Set K),
      (∀ x ∈ S, B c x ∧ Active B t u x) →
      ∃ w : Query ρ → K, ∀ x, code B w x ↔ x ∈ S := by
  let I := {x : K // B c x}
  have : Finite I := (hB.fin c).to_subtype
  let a := fun i : I => 4 * i.val
  have ha : Function.Injective a :=
    fun _ _ he => Subtype.ext (mul_left_cancel₀ (by norm_num : (4 : K) ≠ 0) he)
  filter_upwards [tables hm hB.defn a ha] with t ht u S hs
  choose r hr using fun i : I => hm.squares (t - a i)
  let p := fun i => test B u (r i)
  let q := fun i => test B u (-r i)
  have he : table B p q r := ⟨u, fun _ => ⟨Iff.rfl, Iff.rfl⟩⟩
  obtain ⟨v,hv⟩ := ht p q (fun i => i.val ∈ S) r hr he
  refine ⟨Sum.elim (Sum.elim c (fun _ => t)) (Sum.elim u v), fun x => ?_⟩
  change (B c x ∧ ∃ y : K, y ^ 2 = t - 4 * x ∧
    (test B u y ↔ ¬test B v y)) ↔ x ∈ S
  constructor
  · rintro ⟨hx,y,hy,hd⟩
    by_contra hn
    let i : I := ⟨x,hx⟩
    have hh := hv i
    simp only [ite_eq_right (show i.val ∉ S from hn)] at hh
    have heq : test B v y ↔ test B u y := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hy.trans (hr i).symm) with h | h
      · rw [h]; exact hh.1
      · rw [h]; exact hh.2
    exact iff_not_self (heq.trans hd)
  · intro hx
    let i : I := ⟨x,(hs x hx).1⟩
    have hh := (hv i).2
    simp only [ite_eq_left (show i.val ∈ S from hx), neg_neg] at hh
    exact ⟨i.property, r i, hr i, (active_at (hs x hx).2 (hr i)).trans (not_congr hh.symm)⟩

/-- Inputs for the finite counting argument. -/
def Selectable (B : (ρ → K) → K → Prop) (A : Finset ℕ) : Prop :=
  ∀ U : Finset ℕ, U ⊆ A → ∃ w : Query ρ → K, ∀ x, code B w x ↔ ∃ i ∈ U, (i : K) = x

theorem selectable_of_frequent (hm : Minimal Λ K) (hB : CofinalFamily Λ B)
    {k C : ℕ} (hmany : ∃ᶠ t : K in cofinite, ∃ A : Finset ℕ,
      A ⊆ range k ∧ k ≤ C * A.card ∧ ∃ (c : ρ → K) (z v : K), ∀ i ∈ A,
        ∃ y : K, y ^ 2 = t - 4 * (i : K) ∧ (B c (z + v * y) ↔ ¬B c (z + v * -y))) :
    ∃ A : Finset ℕ, A ⊆ range k ∧ k ≤ C * A.card ∧ Selectable B A := by
  obtain ⟨b,hb⟩ := hB.cover ((range k).image (Nat.cast : ℕ → K))
  obtain ⟨t, ⟨A,hA,hcard,c,z,v,ht⟩, hcode⟩ :=
    (hmany.and_eventually (coding_on hm hB b)).exists
  refine ⟨A,hA,hcard,fun U hU =>
    hcode (Sum.elim c ![z,v]) {x | ∃ i ∈ U, (i : K) = x} ?_⟩
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨hb _ (mem_image_of_mem _ (hA (hU hi))), ht i (hU hi)⟩

end MF.Expansion
