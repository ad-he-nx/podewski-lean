module

public import MinimalFields.Basic

@[expose] public section

/-!
# Dimension in a symmetric minimal field

Write Q for "for cofinitely many". A predicate on tuples is large if it
satisfies the iterated quantifier Q, starting at the last coordinate.

The key lemma `compress` fixes a single output of a relation on n + 1
inputs and projects away one input, retaining a large domain on n inputs.
It only requires binary commutation of Q. In the finite-range case, first
replace the innermost input by Q, then apply induction to the remaining
inputs and lift the resulting projection. No exchange principle for arbitrary
sets or elementary extensions is used here.
-/

open Filter

namespace MF.Dimension

universe u

variable {K : Type u} [Field K]
variable {m n : ℕ} {ι : Type}

/-- A tuple of definable functions. -/
abbrev Vec (f : (ι → K) → Fin n → K) : Prop :=
  ∀ i, DF (fun v => f v i)

theorem vec_cons {f : (ι → K) → Fin n → K} {g : (ι → K) → K}
    (hg : DF g) (hf : Vec f) : Vec (fun v => Fin.cons (g v) (f v)) := by
  intro i
  cases i using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using hg
  | succ i => simpa only [Fin.cons_succ] using hf i

theorem vec_comp {κ : Type} [Finite ι] {f : (ι → K) → Fin n → K}
    (hf : Vec f) (p : ι → κ) :
    Vec (fun w : κ → K => f (w ∘ p)) :=
  fun i => (hf i).comp (fun w => w ∘ p) (fun j => DF.proj (p j))

theorem df_comp {κ : Type} [Finite ι] {f : (ι → K) → K}
    (hf : DF f) (p : ι → κ) : DF (fun w : κ → K => f (w ∘ p)) :=
  hf.comp (fun w => w ∘ p) (fun j => DF.proj (p j))

/-- Definability under substitution of tuples of definable functions. -/
def Relation (R : (Fin n → K) → (Fin m → K) → Prop) : Prop :=
  ∀ {ι : Type} [Finite ι] (f : (ι → K) → Fin n → K) (g : (ι → K) → Fin m → K),
    Vec f → Vec g → D (fun v => R (f v) (g v))

def ScalarRelation (R : (Fin n → K) → K → Prop) : Prop :=
  ∀ {ι : Type} [Finite ι] (f : (ι → K) → Fin n → K) (g : (ι → K) → K),
    Vec f → DF g → D (fun v => R (f v) (g v))

/-- Iterated cofinite quantification. The coordinate at position zero is
quantified innermost. -/
def Large : {n : ℕ} → ((Fin n → K) → Prop) → Prop
  | 0, P => P 0
  | n+1, P => Large (n := n) (fun w => ∀ᶠ z in cofinite, P (Fin.cons z w))

theorem Large.mono {P Q : (Fin n → K) → Prop} (hp : Large P)
    (h : ∀ x, P x → Q x) : Large Q := by
  induction n with
  | zero => exact h 0 hp
  | succ n ih =>
    exact ih (P := fun w => ∀ᶠ z in cofinite, P (Fin.cons z w))
      (Q := fun w => ∀ᶠ z in cofinite, Q (Fin.cons z w)) hp
      (fun _ hw => hw.mono fun _ hz => h _ hz)

theorem Large.and {P Q : (Fin n → K) → Prop} (hp : Large P) (hq : Large Q) :
    Large (fun x => P x ∧ Q x) := by
  induction n with
  | zero => exact And.intro hp hq
  | succ n ih =>
    exact (ih (P := fun w => ∀ᶠ z in cofinite, P (Fin.cons z w))
      (Q := fun w => ∀ᶠ z in cofinite, Q (Fin.cons z w)) hp hq).mono
      (fun _ hw => hw.1.and hw.2)

theorem large_of_forall {P : (Fin n → K) → Prop} (hp : ∀ x, P x) : Large P := by
  induction n with
  | zero => exact hp 0
  | succ n ih =>
    exact ih (P := fun w => ∀ᶠ z in cofinite, P (Fin.cons z w))
      (fun w => Eventually.of_forall fun z => hp _)

variable [Infinite K]

omit [Infinite K] in
/-- Minimality supplies the ultrafilter dichotomy only for definable sets. -/
theorem finite_of_not_cof (hm : Minimal K) {P : K → Prop} (hP : D1 P)
    (hn : ¬ ∀ᶠ x in cofinite, P x) : {x | P x}.Finite :=
  (hm P hP).resolve_right hn

theorem large_or_neg (hm : Minimal K) {P : (Fin n → K) → Prop} (hP : D P) :
    Large P ∨ Large (fun x => ¬ P x) := by
  induction n with
  | zero => exact Classical.em (P 0)
  | succ n ih =>
    have hd : D (fun w : Fin n → K => ∀ᶠ z in cofinite, P (Fin.cons z w)) := by
      apply D.cof hm
      exact hP.comp _ (vec_cons (DF.proj (Sum.inr ())) (fun i => DF.proj (Sum.inl i)))
    refine (ih hd).imp id ?_
    intro h
    apply h.mono
    intro w hw
    have H : D1 (fun z => P (Fin.cons z w)) :=
      hP.comp _ (vec_cons (DF.proj ()) (fun i => DF.const (w i)))
    exact (finite_of_not_cof hm H hw).eventually_cofinite_notMem

/-- Symmetry for binary definable relations with parameters. -/
def Commutes (K : Type u) [Field K] : Prop :=
  ∀ P : K → K → Prop, D2 P →
    (∀ᶠ x in cofinite, ∀ᶠ y in cofinite, P x y) →
    ∀ᶠ y in cofinite, ∀ᶠ x in cofinite, P x y

theorem scalar_cof (hm : Minimal K) {R : (Fin (n+1) → K) → K → Prop}
    (hd : ScalarRelation R) :
    ScalarRelation (fun w : Fin n → K => fun y => ∀ᶠ z in cofinite, R (Fin.cons z w) y) := by
  intro ι _ f g hf hg
  apply D.cof hm
  exact hd _ _ (vec_cons (DF.proj (Sum.inr ())) (vec_comp hf Sum.inl)) (df_comp hg Sum.inl)

omit [Infinite K] in
theorem scalar_ex {R : (Fin (n+1) → K) → K → Prop} (hd : ScalarRelation R) :
    ScalarRelation (fun w : Fin n → K => fun y => ∃ z, R (Fin.cons z w) y) := by
  intro ι _ f g hf hg
  apply D.ex
  exact hd _ _ (vec_cons (DF.proj (Sum.inr ())) (vec_comp hf Sum.inl)) (df_comp hg Sum.inl)

/-- Move a single cofinite quantifier across a tuple. -/
theorem commute_large (hm : Minimal K) (hc : Commutes K)
    {R : (Fin n → K) → K → Prop} (hd : ScalarRelation R)
    (h : Large (fun x => ∀ᶠ y in cofinite, R x y)) :
    ∀ᶠ y in cofinite, Large (fun x => R x y) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    apply ih (scalar_cof hm hd)
    change Large (fun w : Fin n → K =>
      ∀ᶠ z in cofinite, ∀ᶠ y in cofinite, R (Fin.cons z w) y) at h
    apply h.mono
    intro w hw
    refine hc (fun z y => R (Fin.cons z w) y) ?_ hw
    exact hd _ _ (vec_cons (DF.proj false) (fun i => DF.const (w i))) (DF.proj true)

/-- A finite collection of definable sets covering a cofinite subset
has a cofinite member. Here the index set is the range of the relation. -/
theorem finite_choice (hm : Minimal K)
    {R : (Fin (n+1) → K) → K → Prop} (hd : ScalarRelation R)
    (w : Fin n → K) (h : ∀ᶠ z in cofinite, ∃ y, R (Fin.cons z w) y)
    (hn : ¬ ∀ᶠ y in cofinite, ∃ z, R (Fin.cons z w) y) :
    ∃ y, ∀ᶠ z in cofinite, R (Fin.cons z w) y := by
  have H : D1 (fun y => ∃ z, R (Fin.cons z w) y) :=
    scalar_ex hd _ _ (fun i => DF.const (w i)) (DF.proj ())
  have hs := finite_of_not_cof hm H hn
  by_contra hg
  replace hg := not_exists.mp hg
  have hbad : ∀ᶠ z in cofinite, ∀ y ∈ {y | ∃ t, R (Fin.cons t w) y}, ¬ R (Fin.cons z w) y := by
    refine (eventually_all_finite hs).mpr ?_
    intro y _
    have H' : D1 (fun z => R (Fin.cons z w) y) :=
      hd _ _ (vec_cons (DF.proj ()) (fun i => DF.const (w i))) (DF.const y)
    exact (finite_of_not_cof hm H' (hg y)).eventually_cofinite_notMem
  obtain ⟨z, ⟨y, hy⟩, hz⟩ := (h.and hbad).exists
  exact hz y ⟨z, hy⟩ hy

/-- Fix one output and discard one input. The projection is recorded by
its coordinate function, which is all that is needed for finite fibres. -/
theorem compress (hm : Minimal K) (hc : Commutes K)
    {R : (Fin (n+1) → K) → K → Prop} (hd : ScalarRelation R)
    (h : Large (fun x => ∃ y, R x y)) :
    ∃ (y : K) (π : Fin n → Fin (n+1)),
      Large (fun w => ∃ x, x ∘ π = w ∧ R x y) := by
  induction n with
  | zero =>
    change ∀ᶠ z in cofinite, ∃ y, R (Fin.cons z (0 : Fin 0 → K)) y at h
    obtain ⟨z, y, hy⟩ := h.exists
    exact ⟨y, Fin.succ, _, Subsingleton.elim _ _, hy⟩
  | succ n ih =>
    have hD : D (fun w : Fin (n+1) → K =>
        ∀ᶠ y in cofinite, ∃ z, R (Fin.cons z w) y) := by
      apply D.cof hm
      exact scalar_ex hd _ _ (fun i => DF.proj (Sum.inl i)) (DF.proj (Sum.inr ()))
    rcases large_or_neg hm hD with h₁ | h₂
    · obtain ⟨y, hy⟩ := (commute_large hm hc (scalar_ex hd) h₁).exists
      refine ⟨y, Fin.succ, hy.mono ?_⟩
      rintro w ⟨z, hz⟩
      exact ⟨Fin.cons z w, by funext i; simp, hz⟩
    · change Large (fun w : Fin (n+1) → K =>
        ∀ᶠ z in cofinite, ∃ y, R (Fin.cons z w) y) at h
      obtain ⟨y, π, hy⟩ := ih (scalar_cof hm hd)
        ((h.and h₂).mono fun w hw => finite_choice hm hd w hw.1 hw.2)
      let π' : Fin (n+1) → Fin (n+2) := Fin.cons 0 (Fin.succ ∘ π)
      refine ⟨y, π', ?_⟩
      change Large (fun w : Fin n → K =>
        ∀ᶠ z in cofinite, ∃ x, x ∘ π' = Fin.cons z w ∧ R x y)
      apply hy.mono
      rintro w ⟨x, rfl, hx⟩
      apply hx.mono
      intro z hz
      refine ⟨Fin.cons z x, ?_, hz⟩
      funext i
      cases i using Fin.cases <;> simp [π']

/-- Dimension obstruction for one fewer output than inputs. This is the
case of the projection lemma needed for the algebraic-closure argument. -/
theorem no_compression (hm : Minimal K) (hc : Commutes K)
    {R : (Fin (n+1) → K) → (Fin n → K) → Prop} (hd : Relation R)
    (h : Large (fun x => ∃ y, R x y)) (hf : ∀ y, {x | R x y}.Finite) : False := by
  induction n with
  | zero =>
    change ∀ᶠ z in cofinite, ∃ y, R (Fin.cons z (0 : Fin 0 → K)) y at h
    have hfin := (hf 0).image (fun x => x 0)
    obtain ⟨z, ⟨y, hy⟩, hz⟩ := (h.and hfin.eventually_cofinite_notMem).exists
    rw [Subsingleton.elim y 0] at hy
    exact hz ⟨_, hy, Fin.cons_zero ..⟩
  | succ n ih =>
    let T := fun (x : Fin (n+2) → K) (z : K) => ∃ y : Fin n → K, R x (Fin.cons z y)
    have hT : ScalarRelation T := by
      intro ι _ f g hv hg
      apply D.exVec
      exact hd _ _ (vec_comp hv Sum.inl)
        (vec_cons (df_comp hg Sum.inl) (fun i => DF.proj (Sum.inr i)))
    have hlarge : Large (fun x => ∃ z, T x z) := by
      apply h.mono
      rintro x ⟨y, hy⟩
      exact ⟨y 0, Fin.tail y, by simpa using hy⟩
    obtain ⟨z, π, hz⟩ := compress hm hc hT hlarge
    let S := fun (w : Fin (n+1) → K) (y : Fin n → K) =>
      ∃ x, (∀ i, x (π i) = w i) ∧ R x (Fin.cons z y)
    apply ih (R := S)
    · intro ι _ f g hv hg
      apply D.exVec
      apply D.and
      · apply D.iAll
        intro i
        exact (DF.proj (Sum.inr (π i))).eq (df_comp (hv i) Sum.inl)
      · exact hd _ _ (fun i => DF.proj (Sum.inr i))
          (vec_cons (DF.const z) (vec_comp hg Sum.inl))
    · apply hz.mono
      rintro w ⟨x, rfl, y, hy⟩
      exact ⟨y, x, fun _ => rfl, hy⟩
    · intro y
      apply ((hf (Fin.cons z y)).image (fun x => x ∘ π)).subset
      rintro w ⟨x, hw, hx⟩
      exact ⟨x, hx, funext hw⟩

end MF.Dimension
