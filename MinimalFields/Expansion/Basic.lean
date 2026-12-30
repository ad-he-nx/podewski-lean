module

public import Mathlib.Basic.Finite.Sum
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.Definability
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Minimal structures with definable field operations

The language may have arbitrary further symbols. We require only that the
graphs of addition, multiplication and negation are definable with parameters.
-/
open FirstOrder Filter
namespace MF.Expansion

variable {K : Type*} {ι κ α : Type*} {Λ : Language} [Λ.Structure K]

def D (Λ : Language) {K : Type*} [Λ.Structure K] (P : (ι → K) → Prop) : Prop :=
  (Set.univ : Set K).Definable Λ {x | P x}

def DF (Λ : Language) {K : Type*} [Λ.Structure K] (f : (ι → K) → K) : Prop :=
  (Set.univ : Set K).DefinableFun Λ f

def D1 (Λ : Language) {K : Type*} [Λ.Structure K] (P : K → Prop) : Prop :=
  D Λ (fun x : Unit → K => P (x ()))

/-- Unary minimality in this structure, with all parameters allowed. -/
def Minimal (Λ : Language) (K : Type*) [Λ.Structure K] : Prop :=
  ∀ P : K → Prop, D1 Λ P → {x | P x}.Finite ∨ ∀ᶠ x in cofinite, P x

/-- Only the field operations must be definable. -/
class RingOperations (Λ : Language) (K : Type*) [Field K] [Λ.Structure K] : Prop where
  add : DF Λ (fun x : Fin 2 → K => x 0 + x 1)
  mul : DF Λ (fun x : Fin 2 → K => x 0 * x 1)
  neg : DF Λ (fun x : Fin 1 → K => -x 0)

variable {f g : (ι → K) → K} {P Q : (ι → K) → Prop}

theorem DF.proj (i : ι) : DF Λ (fun x : ι → K => x i) :=
  Set.DefinableFun.proj Λ

theorem DF.const (c : K) : DF Λ (fun _ : ι → K => c) :=
  Λ.definableFun_const ι (Set.mem_univ c)

theorem DF.comp [Finite ι] (hf : DF Λ f) (g : (κ → K) → ι → K)
    (hg : ∀ i, DF Λ (fun x => g x i)) : DF Λ (fun x => f (g x)) :=
  Set.DefinableFun.comp (g := g) hg hf

theorem D.comp [Finite ι] (hp : D Λ P) (g : (κ → K) → ι → K)
    (hg : ∀ i, DF Λ (fun x => g x i)) : D Λ (fun x => P (g x)) :=
  Set.Definable.preimage_map (F := g) hg hp

theorem D1.comp {p : K → Prop} (hp : D1 Λ p) (hf : DF Λ f) : D Λ (fun x => p (f x)) :=
  D.comp hp (fun x _ => f x) (fun _ => hf)

section Operations

variable [Field K] [RingOperations Λ K]

theorem DF.add (hf : DF Λ f) (hg : DF Λ g) : DF Λ (fun x => f x + g x) := by
  have h : DF Λ (fun x : Fin 2 → K => x 0 + x 1) :=
    RingOperations.add
  exact h.comp (fun x => ![f x, g x]) (by simp [hf, hg])

theorem DF.mul (hf : DF Λ f) (hg : DF Λ g) : DF Λ (fun x => f x * g x) := by
  have h : DF Λ (fun x : Fin 2 → K => x 0 * x 1) :=
    RingOperations.mul
  exact h.comp (fun x => ![f x, g x]) (by simp [hf, hg])

theorem DF.neg (hf : DF Λ f) : DF Λ (fun x => -f x) := by
  have h : DF Λ (fun x : Fin 1 → K => -x 0) :=
    RingOperations.neg
  exact h.comp (fun x _ => f x) (fun _ => hf)

theorem DF.sub (hf : DF Λ f) (hg : DF Λ g) : DF Λ (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem DF.pow (hf : DF Λ f) (n : ℕ) : DF Λ (fun x => f x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact DF.const _
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

end Operations

theorem DF.eq (hf : DF Λ f) (hg : DF Λ g) : D Λ (fun x => f x = g x) :=
  Set.DefinableFun.ofPred_eq hf hg

theorem D.const (p : Prop) : D Λ (fun _ : ι → K => p) := by
  by_cases h : p
  · simp [D, h]
  · simp [D, h]

theorem D.and (hp : D Λ P) (hq : D Λ Q) : D Λ (fun x => P x ∧ Q x) :=
  Set.Definable.inter hp hq

theorem D.or (hp : D Λ P) (hq : D Λ Q) : D Λ (fun x => P x ∨ Q x) :=
  Set.Definable.union hp hq

theorem D.not (hp : D Λ P) : D Λ (fun x => ¬P x) := Set.Definable.compl hp

theorem D.imp (hp : D Λ P) (hq : D Λ Q) : D Λ (fun x => P x → Q x) := by
  simp only [imp_iff_not_or]
  exact hp.not.or hq

theorem D.iff (hp : D Λ P) (hq : D Λ Q) : D Λ (fun x => P x ↔ Q x) := by
  simp only [iff_iff_implies_and_implies]
  exact (hp.imp hq).and (hq.imp hp)

theorem D.iAll {p : (ι → K) → α → Prop} [Finite α] (h : ∀ i, D Λ (fun x => p x i)) :
    D Λ (fun x => ∀ i, p x i) := by
  unfold D
  rw [Set.ofPred_forall]
  exact Set.definable_iInter_of_finite h

theorem D.iEx {p : (ι → K) → α → Prop} [Finite α] (h : ∀ i, D Λ (fun x => p x i)) :
    D Λ (fun x => ∃ i, p x i) := by
  unfold D
  rw [Set.ofPred_exists]
  exact Set.definable_iUnion_of_finite h

theorem D.exVec {p : (ι → K) → (κ → K) → Prop} [Finite κ]
    (h : D Λ (fun x : ι ⊕ κ → K => p (x ∘ Sum.inl) (x ∘ Sum.inr))) :
    D Λ (fun x => ∃ y, p x y) :=
  Set.Definable.exists_of_finite h

theorem D.allVec {p : (ι → K) → (κ → K) → Prop} [Finite κ]
    (h : D Λ (fun x : ι ⊕ κ → K => p (x ∘ Sum.inl) (x ∘ Sum.inr))) :
    D Λ (fun x => ∀ y, p x y) :=
  Set.Definable.forall_of_finite h

theorem D.ex {p : (ι → K) → K → Prop}
    (h : D Λ (fun x : ι ⊕ Unit → K => p (x ∘ Sum.inl) (x (.inr ())))) :
    D Λ (fun x => ∃ y, p x y) := by
  have e : (fun x => ∃ y, p x y) = (fun x => ∃ y : Unit → K, p x (y ())) := by
    funext x; exact propext ⟨fun ⟨y,h⟩ => ⟨fun _ => y,h⟩, fun ⟨y,h⟩ => ⟨y (),h⟩⟩
  rw [e]
  exact D.exVec (p := fun x y => p x (y ())) h

theorem D.all {p : (ι → K) → K → Prop}
    (h : D Λ (fun x : ι ⊕ Unit → K => p (x ∘ Sum.inl) (x (.inr ())))) :
    D Λ (fun x => ∀ y, p x y) := by
  simpa only [not_exists, not_not] using (D.ex (p := fun x y => ¬p x y) h.not).not

theorem Minimal.eventually_of_frequently (hm : Minimal Λ K) {p : K → Prop}
    (hd : D1 Λ p) (h : ∃ᶠ x in cofinite, p x) : ∀ᶠ x in cofinite, p x :=
  (hm p hd).resolve_left (frequently_cofinite_iff_infinite.mp h)

/-- A uniformly definable relation indexed by tuples. -/
def FamilyDef (Λ : Language) {K I : Type*} [Λ.Structure K]
    (B : (I → K) → K → Prop) : Prop :=
  D Λ (fun x : I ⊕ Unit → K => B (x ∘ Sum.inl) (x (.inr ())))

theorem FamilyDef.comp {I : Type*} [Finite I] {B : (I → K) → K → Prop}
    (hd : FamilyDef Λ B) {v : (ι → K) → I → K}
    (hv : ∀ i, DF Λ (fun x => v x i)) (hf : DF Λ f) :
    D Λ (fun x => B (v x) (f x)) := by
  refine D.comp hd (fun x => Sum.elim (v x) (fun _ => f x)) ?_
  rintro (i | i)
  · exact hv i
  · exact hf

structure CofinalFamily (Λ : Language) {K I : Type*} [Λ.Structure K]
    (B : (I → K) → K → Prop) : Prop where
  defn : FamilyDef Λ B
  fin : ∀ c, {x | B c x}.Finite
  cover : ∀ s : Finset K, ∃ c, ∀ x ∈ s, B c x

variable [Field K] [CharZero K] [RingOperations Λ K]

theorem Minimal.squares (hm : Minimal Λ K) (x : K) : ∃ y : K, y ^ 2 = x := by
  have hd : D1 Λ (fun t : K => ∃ y, y ^ 2 = t) := by
    unfold D1
    apply D.ex
    exact ((DF.proj _).pow 2).eq (DF.proj _)
  have hi : Function.Injective (fun n : ℕ => (n : K) ^ 2) := by
    intro m n e
    dsimp at e
    rw [← Nat.cast_pow, ← Nat.cast_pow] at e
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) (Nat.cast_injective e)
  have h : ∀ᶠ t : K in cofinite, ∃ y, y ^ 2 = t :=
    hm.eventually_of_frequently hd <| frequently_cofinite_iff_infinite.mpr <|
      Set.infinite_of_injective_forall_mem hi fun n => ⟨(n : K),rfl⟩
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  have hmul : Function.Injective (fun t => x * t) := fun _ _ e => mul_left_cancel₀ hx e
  obtain ⟨t, ⟨u,hu⟩, ⟨v,hv⟩, ht⟩ :=
    (h.and ((hmul.tendsto_cofinite.eventually h).and (eventually_cofinite_ne 0))).exists
  exact ⟨v / u, by rw [div_pow, hv, hu, mul_div_cancel_right₀ _ ht]⟩

end MF.Expansion
