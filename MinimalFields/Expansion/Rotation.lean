module

public import MinimalFields.Expansion.Basic
public import MinimalFields.RotationAffine
public import Mathlib.Algebra.Ring.CharZero
public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Order.Filter.Finite
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Separation.Basic

@[expose] public section

/-!
# Independent sign changes at generic square-root fibres

We work entirely in the original field. For a test on a tuple of roots,
consider the sign patterns preserving the test on **all** choices of roots
for cofinitely many parameters. We require this preservation also after every
invertible affine relabelling of a given pattern on the field.

To exhibit a pattern which differs at 0 and 1 we prescribe the ratio of
the corresponding roots. A finite list of tests, together with all their
sign variants, gives a finite truth table. Realizability of each table is a
unary definable condition on the ratio, hence unchanged under negation for
cofinitely many ratios. Compactness of the product of two-point spaces combines
the finite witnesses. Boolean affine interpolation then gives arbitrary signs
on each finite set of distinct labels.
-/

open Filter

namespace MF.Expansion
namespace Rotation

variable {K : Type*} [Field K] {ι : Type*}
variable {Λ : FirstOrder.Language} [Λ.Structure K] [RingOperations Λ K]

private def flip (b : Bool) (x : K) := if b then -x else x

private lemma flip_xor (b c : Bool) (x : K) :
    flip (b ^^ c) x = flip c (flip b x) := by cases b <;> cases c <;> simp [flip]

private lemma flip_mul (b : Bool) (x y : K) :
    flip b (x * y) = x * flip b y := by cases b <;> simp [flip]

private lemma flip_comm (b c : Bool) (x : K) :
    flip b (flip c x) = flip c (flip b x) := by cases b <;> cases c <;> rfl

private lemma flip_sq (b : Bool) (x : K) : (flip b x) ^ 2 = x ^ 2 := by
  cases b <;> simp [flip]

private lemma flip_of_sq {x y : K} (h : x ^ 2 = y ^ 2) : ∃ b, flip b x = y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e | e
  · exact ⟨false, e⟩
  · exact ⟨true, by simp [flip, e]⟩

private def atPoint (a : ι → K) (P : (ι → K) → Prop) (s : ι → Bool) (t : K) : Prop :=
  ∀ r : ι → K, (∀ i, r i ^ 2 = t - a i) → (P r ↔ P (fun i => flip (s i) (r i)))

private def period (a : ι → K) (P : (ι → K) → Prop) (s : ι → Bool) : Prop :=
  ∀ᶠ t in cofinite, atPoint a P s t

private lemma period_xor {a : ι → K} {P : (ι → K) → Prop} {s v : ι → Bool}
    (hs : period a P s) (hv : period a P v) :
    period a P (fun i => s i ^^ v i) := by
  unfold period at *
  filter_upwards [hs, hv] with t hs' hv' r hr
  have he := hv' (fun i => flip (s i) (r i)) (fun i => (flip_sq _ _).trans (hr i))
  simp only [flip_xor]
  exact (hs' r hr).trans he

variable {C δ : Type*}

/-- The truth table of a finite collection of rescaled tests, at every
sign choice, with a prescribed ratio between the distinguished roots. -/
private def realizes (b : δ → K) (i j : δ) (L : C → ι → δ) (w : C → K)
    (P : (ι → K) → Prop) (B : C → (ι → Bool) → Prop) (q : K) : Prop :=
  ∃ (t : K) (r : δ → K), (∀ d, r d ^ 2 = t - b d) ∧ r i = q * r j ∧
    ∀ c v, P (fun k => flip (v k) (w c * r (L c k))) ↔ B c v

section Definability

variable [Finite ι] [Finite C] [Finite δ]

private lemma df_flip {α : Type*} (e : Bool) {f : (α → K) → K} (hf : DF Λ f) :
    DF Λ (fun x => flip e (f x)) := by
  cases e
  · exact hf
  · exact hf.neg

private lemma d_atPoint (a : ι → K) {P : (ι → K) → Prop} (hP : D Λ P) (s : ι → Bool) :
    D1 Λ (atPoint a P s) := by
  unfold D1 atPoint
  apply D.allVec
  refine D.imp (D.iAll fun i => ?_) (D.iff (hP.comp _ fun i => ?_) (hP.comp _ fun i => ?_))
  · exact ((DF.proj (Sum.inr i)).pow 2).eq ((DF.proj (Sum.inl ())).sub (DF.const (a i)))
  · exact DF.proj (Sum.inr i)
  · exact df_flip (s i) (DF.proj (Sum.inr i))

private lemma d_realizes (b : δ → K) (i j : δ) (L : C → ι → δ) (w : C → K)
    {P : (ι → K) → Prop} (hP : D Λ P) (B : C → (ι → Bool) → Prop) :
    D1 Λ (realizes b i j L w P B) := by
  unfold D1 realizes
  apply D.ex
  apply D.exVec
  refine D.and (D.iAll fun d => ?_) (D.and ?_ (D.iAll fun c => D.iAll fun v => ?_))
  · exact ((DF.proj (Sum.inr d)).pow 2).eq
      ((DF.proj (Sum.inl (Sum.inr ()))).sub (DF.const (b d)))
  · exact (DF.proj (Sum.inr i)).eq ((DF.proj (Sum.inl (Sum.inl ()))).mul (DF.proj (Sum.inr j)))
  · refine D.iff (hP.comp _ fun k => ?_) (D.const (B c v))
    exact df_flip (v k) ((DF.const (w c)).mul (DF.proj (Sum.inr (L c k))))

private lemma generic_period (hmin : Minimal Λ K) (a : ι → K)
    {P : (ι → K) → Prop} (hP : D Λ P) :
    ∀ᶠ t in cofinite, ∀ s, atPoint a P s t → period a P s := by
  refine eventually_all.mpr fun s => ?_
  rcases hmin _ (d_atPoint a hP s) with hf | hc
  · exact hf.eventually_cofinite_notMem.mono fun _ he ha => (he ha).elim
  · exact Eventually.of_forall fun _ _ => hc

private lemma generic_neg (hmin : Minimal Λ K) (b : δ → K) (i j : δ)
    (L : C → ι → δ) (w : C → K) {P : (ι → K) → Prop} (hP : D Λ P) :
    ∀ᶠ q in cofinite, ∀ B, realizes b i j L w P B q → realizes b i j L w P B (-q) := by
  refine eventually_all.mpr fun B => ?_
  rcases hmin _ (d_realizes b i j L w hP B) with hf | hc
  · exact hf.eventually_cofinite_notMem.mono fun _ he ha => (he ha).elim
  · have hi : Function.Injective (fun x : K => -x) := fun _ _ h => neg_inj.mp h
    exact (hi.tendsto_cofinite.eventually hc).mono fun _ he _ => he

end Definability

/-- The ratio of two roots at labels 0 and 1 determines their base point. -/
private lemma solve_ratio {t r s q : K} (hr : r ^ 2 = t) (hs : s ^ 2 = t - 1)
    (hq : r = q * s) : t = q ^ 2 / (q ^ 2 - 1) := by
  rw [hq, mul_pow, hs] at hr
  have hn : q ^ 2 - 1 ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he, one_mul] at hr
    exact one_ne_zero (show (1 : K) = 0 by linear_combination -hr)
  rw [eq_div_iff hn]
  linear_combination hr

private abbrev Aff (K : Type*) [Field K] := K × {z : K // z ≠ 0}

private def label (c : Aff K) (a : K) := c.1 + a * c.2.val

variable [CharZero K] [Finite ι]

/-- Simultaneous sign witnesses for any finite list of affine substitutions. -/
private lemma separate_finite (hmin : Minimal Λ K) (hpow : ∀ x : K, ∃ y : K, y ^ 2 = x)
    (a : ι → K) {P : (ι → K) → Prop} (hP : D Λ P) [Finite C] (f : C → Aff K) :
    ∃ g : K → Bool, g 0 ≠ g 1 ∧ ∀ c, period a P (fun k => g (label (f c) (a k))) := by
  classical
  let A := insert (0 : K) (insert 1 (Set.range fun p : C × ι => label (f p.1) (a p.2)))
  have hA : A.Finite := ((Set.finite_range _).insert 1).insert 0
  let : Finite A := hA
  let i : A := ⟨0, Set.mem_insert _ _⟩
  let j : A := ⟨1, Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩
  let L : C → ι → A := fun c k =>
    ⟨label (f c) (a k), Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨(c,k), rfl⟩)⟩
  choose w hw using fun c => hpow (f c).2.val⁻¹
  have hq := generic_neg hmin (fun d : A => d.val) i j L w hP
  let bad := {q | ¬ ∀ B, realizes (fun d : A => d.val) i j L w P B q →
      realizes (fun d : A => d.val) i j L w P B (-q)}
  have hbad : bad.Finite := eventually_cofinite.mp hq
  have htgen : ∀ᶠ t in cofinite, ∀ c s, atPoint a P s ((t - (f c).1) / (f c).2.val) →
      period a P s := by
    refine eventually_all.mpr fun c => ?_
    have hi : Function.Injective (fun t : K => (t - (f c).1) / (f c).2.val) :=
      fun _ _ e => sub_left_inj.mp ((div_left_inj₀ (f c).2.property).mp e)
    exact hi.tendsto_cofinite.eventually (generic_period hmin a hP)
  obtain ⟨t, hgen, hne, h0, h1⟩ := (htgen.and
    (((hbad.image (fun q => q ^ 2 / (q ^ 2 - 1))).eventually_cofinite_notMem).and
    ((eventually_cofinite_ne 0).and (eventually_cofinite_ne 1)))).exists
  choose R hR using fun d : A => hpow (t - d.val)
  have hRi : R i ^ 2 = t := (hR i).trans (sub_zero _)
  have hRj : R j ^ 2 = t - 1 := hR j
  have hRjn : R j ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide)] at hRj
    exact h1 (sub_eq_zero.mp hRj.symm)
  let q := R i / R j
  have hqR : R i = q * R j := (div_mul_cancel₀ _ hRjn).symm
  have hout : q ∉ bad := fun h => hne ⟨q, h, (solve_ratio hRi hRj hqR).symm⟩
  let B := fun c (v : ι → Bool) => P (fun k => flip (v k) (w c * R (L c k)))
  have hreal : realizes (fun d : A => d.val) i j L w P B q :=
    ⟨t, R, hR, hqR, fun _ _ => Iff.rfl⟩
  obtain ⟨t', S, hS, hqS, htest⟩ := (not_not.mp hout) B hreal
  have hSi : S i ^ 2 = t' := (hS i).trans (sub_zero _)
  have heq : t' = t := by
    rw [solve_ratio hSi (show S j ^ 2 = t' - 1 from hS j) hqS,
      solve_ratio hRi hRj hqR, neg_sq]
  rw [heq] at hS hSi
  choose e he using fun d => flip_of_sq ((hR d).trans (hS d).symm)
  let g : K → Bool := fun x => if hx : x ∈ A then e ⟨x, hx⟩ else false
  have hg (d : A) : flip (g d.val) (R d) = S d := by
    simpa only [g, dite_eq_left d.property] using he d
  refine ⟨g, ?_, ?_⟩
  · intro hn
    have hpos : S i = q * S j := by
      rw [← hg i, ← hg j, hqR, flip_mul]
      exact congrArg (fun u => q * flip u (R j)) hn
    have hzero : S i = 0 := CharZero.eq_neg_self_iff.mp
      (calc S i = -q * S j := hqS
            _ = -(S i) := by rw [neg_mul, ← hpos])
    exact h0 (by rw [← hSi, hzero, zero_pow (by decide)])
  · intro c
    apply hgen c
    intro r hr
    have hbase (k : ι) : (w c * R (L c k)) ^ 2 = r k ^ 2 := by
      rw [mul_pow, hw, hR, hr]
      change (f c).2.val⁻¹ * (t - ((f c).1 + a k * (f c).2.val)) =
        (t - (f c).1) / (f c).2.val - a k
      have hz := (f c).2.property
      field_simp
      ring
    choose v hv using fun k => flip_of_sq (hbase k)
    have hfirst : (fun k => flip (v k) (w c * R (L c k))) = r := funext hv
    have hsecond : (fun k => flip (v k) (w c * S (L c k))) =
        (fun k => flip (g (label (f c) (a k))) (r k)) := by
      funext k
      rw [← hg (L c k), ← flip_mul, flip_comm, hv]
    have ht := (htest c v).symm
    unfold B at ht
    rw [hfirst, hsecond] at ht
    exact ht

private def stable (a : ι → K) (P : (ι → K) → Prop) (g : K → Bool) : Prop :=
  ∀ c : Aff K, period a P (fun k => g (label c (a k)))

private lemma separate (hmin : Minimal Λ K) (hpow : ∀ x : K, ∃ y : K, y ^ 2 = x)
    (a : ι → K) {P : (ι → K) → Prop} (hP : D Λ P) :
    ∃ g : K → Bool, g 0 ≠ g 1 ∧ stable a P g := by
  let T : Aff K → Set (K → Bool) := fun c =>
    {g | g 0 ≠ g 1 ∧ period a P (fun k => g (label c (a k)))}
  have closed (c : Aff K) : IsClosed (T c) := by
    let π : (K → Bool) → Bool × Bool × (ι → Bool) :=
      fun g => (g 0, g 1, fun k => g (label c (a k)))
    have hc : Continuous π := (continuous_apply _).prodMk ((continuous_apply _).prodMk
      (continuous_pi fun k => continuous_apply _))
    exact (isClosed_discrete {u : Bool × Bool × (ι → Bool) |
      u.1 ≠ u.2.1 ∧ period a P u.2.2}).preimage hc
  have fip (s : Finset (Aff K)) : (⋂ c ∈ s, T c).Nonempty := by
    obtain ⟨g, hg, hp⟩ := separate_finite hmin hpow a hP (fun c : s => c.val)
    exact ⟨g, Set.mem_iInter₂.mpr fun c hc => ⟨hg, hp ⟨c, hc⟩⟩⟩
  obtain ⟨g, hg⟩ := CompactSpace.iInter_nonempty closed fip
  have hall := Set.mem_iInter.mp hg
  exact ⟨g, (hall ⟨0, 1, one_ne_zero⟩).1, fun c => (hall c).2⟩

private lemma all_periods (hmin : Minimal Λ K) (hpow : ∀ x : K, ∃ y : K, y ^ 2 = x)
    (a : ι → K) (ha : Function.Injective a) {P : (ι → K) → Prop} (hP : D Λ P)
    (s : ι → Bool) : period a P s := by
  obtain ⟨g, hn, hg⟩ := separate hmin hpow a hP
  have hxor : ∀ u v, stable a P u → stable a P v → stable a P (fun b => u b ^^ v b) :=
    fun _ _ hu hv c => period_xor (hu c) (hv c)
  have haff (y z : K) (hz : z ≠ 0) : stable a P (fun b => g (y + b * z)) := by
    intro c
    let c' : Aff K := (y + c.1 * z, ⟨c.2.val * z, mul_ne_zero c.2.property hz⟩)
    have hlabel (x) : y + label c x * z = label c' x := by
      dsimp [label, c']
      ring
    simp only [hlabel]
    exact hg c'
  obtain ⟨h, hh, he⟩ := MF.Rotation.interpolate _ hxor g haff hn a ha s
  simpa only [label, mul_one, zero_add, he] using hh ⟨0, 1, one_ne_zero⟩

end Rotation

/-- Independent sign changes at distinct labels preserve any definable test
on the square roots of a common parameter minus those labels, outside finitely
many values of the parameter. -/
theorem eventually_rotation {K : Type*} [Field K] [CharZero K]
    {Λ : FirstOrder.Language} [Λ.Structure K] [RingOperations Λ K]
    (hmin : Minimal Λ K) (hpow : ∀ x : K, ∃ y : K, y ^ 2 = x)
    {ι : Type*} [Finite ι] (a : ι → K) (ha : Function.Injective a)
    (P : (ι → K) → Prop) (hP : D Λ P) (h : ι → Prop) [DecidablePred h] :
    ∀ᶠ t in cofinite, ∀ r : ι → K, (∀ i, r i ^ 2 = t - a i) →
      (P r ↔ P (fun i => if h i then -r i else r i)) := by
  simpa only [Rotation.period, Rotation.atPoint, Rotation.flip, decide_eq_true_eq] using
    Rotation.all_periods hmin hpow a ha hP (fun i => decide (h i))

end MF.Expansion
