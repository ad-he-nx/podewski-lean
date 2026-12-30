module

public import Mathlib.Basic.Finite.Sum
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.Definability
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Algebra.Field.Basic

@[expose] public section

/-!
# Definability with arbitrary parameters in one field

The ring operations are interpreted using the given field instance. The predicates
below are wrappers for mathlib's semantics. Quantification over a tuple uses a
finite index type.
-/
open FirstOrder Filter
namespace MF

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

variable {K : Type*} [Field K] {ι κ α : Type*}

def D (P : (ι → K) → Prop) : Prop :=
  (Set.univ : Set K).Definable Language.ring {x | P x}

def DF (f : (ι → K) → K) : Prop :=
  (Set.univ : Set K).DefinableFun Language.ring f

def D1 (P : K → Prop) : Prop := D (fun x : Unit → K => P (x ()))

def D2 (P : K → K → Prop) : Prop := D (fun x : Bool → K => P (x false) (x true))

/-- The unary finite/cofinite property in the given structure alone.
Infinitude will follow from characteristic zero. -/
def Minimal (K : Type*) [Field K] : Prop :=
  ∀ P : K → Prop, D1 P → {x | P x}.Finite ∨ ∀ᶠ x in cofinite, P x

variable {f g : (ι → K) → K} {P Q : (ι → K) → Prop}

theorem DF.proj (i : ι) : DF (fun x : ι → K => x i) :=
  Set.DefinableFun.proj Language.ring

theorem DF.const (c : K) : DF (fun _ : ι → K => c) :=
  Language.ring.definableFun_const ι (Set.mem_univ c)

theorem DF.comp [Finite ι] (hf : DF f) (g : (κ → K) → ι → K)
    (hg : ∀ i, DF (fun x => g x i)) : DF (fun x => f (g x)) :=
  Set.DefinableFun.comp (g := g) hg hf

theorem D.comp [Finite ι] (hp : D P) (g : (κ → K) → ι → K)
    (hg : ∀ i, DF (fun x => g x i)) : D (fun x => P (g x)) :=
  Set.Definable.preimage_map (F := g) hg hp

theorem D1.comp {p : K → Prop} (hp : D1 p) (hf : DF f) : D (fun x => p (f x)) :=
  D.comp hp (fun x _ => f x) (fun _ => hf)

theorem D2.comp {p : K → K → Prop} (hp : D2 p) (hf : DF f) (hg : DF g) :
    D (fun x => p (f x) (g x)) :=
  D.comp hp (fun x b => if b then g x else f x) (by intro i; cases i; exact hf; exact hg)

theorem DF.add (hf : DF f) (hg : DF g) : DF (fun x => f x + g x) := by
  have h : DF (fun x : Fin 2 → K => x 0 + x 1) :=
    Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol Ring.addFunc)
  exact h.comp (fun x => ![f x, g x]) (by simp [hf, hg])

theorem DF.mul (hf : DF f) (hg : DF g) : DF (fun x => f x * g x) := by
  have h : DF (fun x : Fin 2 → K => x 0 * x 1) :=
    Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol Ring.mulFunc)
  exact h.comp (fun x => ![f x, g x]) (by simp [hf, hg])

theorem DF.neg (hf : DF f) : DF (fun x => -f x) := by
  have h : DF (fun x : Fin 1 → K => -x 0) :=
    Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol Ring.negFunc)
  exact h.comp (fun x _ => f x) (fun _ => hf)

theorem DF.sub (hf : DF f) (hg : DF g) : DF (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem DF.pow (hf : DF f) (n : ℕ) : DF (fun x => f x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact DF.const _
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

theorem DF.eq (hf : DF f) (hg : DF g) : D (fun x => f x = g x) :=
  Set.DefinableFun.ofPred_eq hf hg

theorem D.const (p : Prop) : D (fun _ : ι → K => p) := by
  by_cases h : p
  · simp [D, h]
  · simp [D, h]

theorem D.and (hp : D P) (hq : D Q) : D (fun x => P x ∧ Q x) :=
  Set.Definable.inter hp hq

theorem D.or (hp : D P) (hq : D Q) : D (fun x => P x ∨ Q x) :=
  Set.Definable.union hp hq

theorem D.not (hp : D P) : D (fun x => ¬P x) := Set.Definable.compl hp

theorem D.imp (hp : D P) (hq : D Q) : D (fun x => P x → Q x) := by
  simp only [imp_iff_not_or]
  exact hp.not.or hq

theorem D.iff (hp : D P) (hq : D Q) : D (fun x => P x ↔ Q x) := by
  simp only [iff_iff_implies_and_implies]
  exact (hp.imp hq).and (hq.imp hp)

theorem D.iAll {p : (ι → K) → α → Prop} [Finite α] (h : ∀ i, D (fun x => p x i)) :
    D (fun x => ∀ i, p x i) := by
  unfold D
  rw [Set.ofPred_forall]
  exact Set.definable_iInter_of_finite h

theorem D.iEx {p : (ι → K) → α → Prop} [Finite α] (h : ∀ i, D (fun x => p x i)) :
    D (fun x => ∃ i, p x i) := by
  unfold D
  rw [Set.ofPred_exists]
  exact Set.definable_iUnion_of_finite h

theorem D.exVec {p : (ι → K) → (κ → K) → Prop} [Finite κ]
    (h : D (fun x : ι ⊕ κ → K => p (x ∘ Sum.inl) (x ∘ Sum.inr))) :
    D (fun x => ∃ y, p x y) :=
  Set.Definable.exists_of_finite h

theorem D.allVec {p : (ι → K) → (κ → K) → Prop} [Finite κ]
    (h : D (fun x : ι ⊕ κ → K => p (x ∘ Sum.inl) (x ∘ Sum.inr))) :
    D (fun x => ∀ y, p x y) :=
  Set.Definable.forall_of_finite h

theorem D.ex {p : (ι → K) → K → Prop}
    (h : D (fun x : ι ⊕ Unit → K => p (x ∘ Sum.inl) (x (.inr ())))) :
    D (fun x => ∃ y, p x y) := by
  have e : (fun x => ∃ y, p x y) = (fun x => ∃ y : Unit → K, p x (y ())) := by
    funext x; exact propext ⟨fun ⟨y,h⟩ => ⟨fun _ => y,h⟩, fun ⟨y,h⟩ => ⟨y (),h⟩⟩
  rw [e]
  exact D.exVec (p := fun x y => p x (y ())) h

theorem D.all {p : (ι → K) → K → Prop}
    (h : D (fun x : ι ⊕ Unit → K => p (x ∘ Sum.inl) (x (.inr ())))) :
    D (fun x => ∀ y, p x y) := by
  simpa only [not_exists, not_not] using (D.ex (p := fun x y => ¬p x y) h.not).not

theorem Minimal.eventually_of_frequently (hm : Minimal K) {p : K → Prop}
    (hd : D1 p) (h : ∃ᶠ x in cofinite, p x) : ∀ᶠ x in cofinite, p x :=
  (hm p hd).resolve_left (frequently_cofinite_iff_infinite.mp h)

/-- A definable unary set is cofinite exactly when two translates cover the field. -/
theorem Minimal.cof_iff [Infinite K] (hm : Minimal K) {p : K → Prop} (hd : D1 p) :
    (∀ᶠ x in cofinite, p x) ↔ ∃ z, ∀ x, p x ∨ p (x + z) := by
  constructor
  · intro hp
    have hfin := eventually_cofinite.mp hp
    have e : ∀ᶠ z : K in cofinite, ∀ x ∈ {x | ¬p x}, p (x + z) := by
      apply (eventually_all_finite hfin).mpr
      intro x _
      exact (show Function.Injective (fun y : K => x + y) from
        fun _ _ h => add_left_cancel h).tendsto_cofinite.eventually hp
    obtain ⟨z,hz⟩ := e.exists
    exact ⟨z,fun x => or_iff_not_imp_left.mpr (hz x)⟩
  · rintro ⟨z,hz⟩
    rcases hm p hd with h|h
    · have hnot : ∀ᶠ x in cofinite, ¬p x := h.eventually_cofinite_notMem
      have h' := (show Function.Injective (fun x : K => x + z) from
        fun _ _ h => add_right_cancel h).tendsto_cofinite.eventually hnot
      obtain ⟨x,hx,hx'⟩ := (hnot.and h').exists
      exact False.elim (hx' ((hz x).resolve_left hx))
    · exact h

theorem D.cof [Infinite K] [Finite ι] (hm : Minimal K) {p : (ι → K) → K → Prop}
    (h : D (fun x : ι ⊕ Unit → K => p (x ∘ Sum.inl) (x (.inr ())))) :
    D (fun x => ∀ᶠ y in cofinite, p x y) := by
  have hd (x : ι → K) : D1 (p x) :=
    h.comp (fun y => Sum.elim x y) (by
      rintro (i|i)
      · exact DF.const _
      · exact DF.proj _)
  simp_rw [fun x => hm.cof_iff (hd x)]
  apply D.ex
  apply D.all
  apply D.or
  · exact h.comp (fun x => Sum.elim (x ∘ Sum.inl ∘ Sum.inl) (x ∘ Sum.inr)) (by
      rintro (i|i) <;> exact DF.proj _)
  · exact h.comp (fun x => Sum.elim (x ∘ Sum.inl ∘ Sum.inl)
        (fun i => x (.inr i) + x (.inl (.inr ())))) (by
      rintro (i|i)
      · exact DF.proj _
      · exact (DF.proj _).add (DF.proj _))

end MF
