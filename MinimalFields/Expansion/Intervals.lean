module

public import MinimalFields.Expansion.Coding
public import MinimalFields.Counting

@[expose] public section

/-!
# From two coded sets to the natural numbers

An instance of `window` is a rescaled difference set intersected with a
finite fibre. Every instance is finite, and the number of parameters is
constant. The endpoint formula below uses this last fact essentially.
-/

open Filter Finset
namespace MF.Expansion

variable {K : Type*} [Field K] {ρ : Type*} [Finite ρ] {B : (ρ → K) → K → Prop}
variable {Λ : FirstOrder.Language} [Λ.Structure K] [RingOperations Λ K]

abbrev Parameters (ρ : Type*) := (ρ ⊕ Unit) ⊕ Query ρ ⊕ Query ρ

def window (B : (ρ → K) → K → Prop) (w : Parameters ρ → K) (x : K) : Prop :=
  B (fun i => w (.inl (.inl i))) x ∧ ∃ a b : K,
    code B (fun i => w (.inr (.inl i))) a ∧
    code B (fun i => w (.inr (.inr i))) b ∧
    a - b = w (.inl (.inr ())) * x

theorem d_window {ι : Type*} [Finite ι] (hd : FamilyDef Λ B) {w : (ι → K) → Parameters ρ → K}
    {f : (ι → K) → K} (hw : ∀ i, DF Λ (fun x => w x i)) (hf : DF Λ f) :
    D Λ (fun x => window B (w x) (f x)) := by
  unfold window
  refine (hd.comp (fun _ => hw _) hf).and ?_
  apply D.ex
  apply D.ex
  let g := fun x : (ι ⊕ Unit) ⊕ Unit → K => x ∘ Sum.inl ∘ Sum.inl
  have hg (i : ι) : DF Λ (fun x => g x i) := DF.proj _
  have h (i : Parameters ρ) := (hw i).comp g hg
  refine D.and (d_code hd (fun i => h _) (DF.proj _)) ?_
  exact D.and (d_code hd (fun i => h _) (DF.proj _))
    (((DF.proj _).sub (DF.proj _)).eq ((h _).mul (hf.comp g hg)))

/-- A finite successor path starting at zero can stop only at x. -/
def endpoint (B : (ρ → K) → K → Prop) (x : K) : Prop :=
  ∃ w, window B w 0 ∧ ∀ z, window B w z → z = x ∨ window B w (z + 1)

theorem d_endpoint (hd : FamilyDef Λ B) : D1 Λ (endpoint B) := by
  unfold D1 endpoint
  apply D.exVec
  refine D.and (d_window hd (fun i => DF.proj _) (DF.const 0)) ?_
  apply D.all
  refine D.imp (d_window hd (fun i => DF.proj _) (DF.proj _)) ?_
  exact D.or ((DF.proj _).eq (DF.proj _))
    (d_window hd (fun i => DF.proj _) ((DF.proj _).add (DF.const 1)))

variable [CharZero K]

omit [Finite ρ] [RingOperations Λ K] in
theorem endpoint_nat (hB : CofinalFamily Λ B) {x : K} (hx : endpoint B x) :
    ∃ n : ℕ, (n : K) = x := by
  obtain ⟨w,h0,hs⟩ := hx
  by_contra hn
  have hall (n : ℕ) : window B w (n : K) := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [Nat.cast_succ]
      exact (hs _ ih).resolve_left fun e => hn ⟨n,e⟩
  exact Set.infinite_of_injective_forall_mem (Nat.cast_injective (R := K))
    (fun n => (hall n).1) (hB.fin (fun i => w (.inl (.inl i))))

omit [Finite ρ] [RingOperations Λ K] in
theorem exact_window (hB : CofinalFamily Λ B) {C : ℕ}
    (hsel : ∀ k : ℕ, k ≠ 0 →
      ∃ A : Finset ℕ, A ⊆ range k ∧ k ≤ C * A.card ∧ Selectable B A)
    (n : ℕ) :
    ∃ w, ∀ x : K, window B w x ↔ ∃ i : Fin (n + 1), x = (i.val : K) := by
  classical
  obtain ⟨c,hc⟩ := hB.cover ((range (n+1)).image (Nat.cast : ℕ → K))
  obtain ⟨k,hk,hk'⟩ := difference_interval C (n+1) (Nat.succ_pos _) (hB.fin c)
  obtain ⟨A,hA,hcard,hpick⟩ := hsel k hk
  obtain ⟨d,U,V,_,hU,hV,hUV⟩ := hk' A hA hcard
  obtain ⟨u,hu⟩ := hpick U hU
  obtain ⟨v,hv⟩ := hpick V hV
  refine ⟨Sum.elim (Sum.elim c (fun _ => d)) (Sum.elim u v), fun x => ?_⟩
  change (B c x ∧ ∃ a b, code B u a ∧ code B v b ∧ a - b = d * x) ↔ _
  constructor
  · rintro ⟨hx, a, b, ha, hb, he⟩
    obtain ⟨i,hi,rfl⟩ := (hu a).mp ha
    obtain ⟨j,hj,rfl⟩ := (hv b).mp hb
    exact (hUV x hx).mp ⟨i,hi,j,hj,he⟩
  · rintro ⟨i,rfl⟩
    have hx := hc _ (mem_image_of_mem _ (mem_range.mpr i.isLt))
    obtain ⟨a,ha,b,hb,he⟩ := (hUV _ hx).mpr ⟨i,rfl⟩
    exact ⟨hx,a,b,(hu _).mpr ⟨a,ha,rfl⟩,(hv _).mpr ⟨b,hb,rfl⟩,he⟩

theorem not_selectable (hm : Minimal Λ K) (hB : CofinalFamily Λ B) {C : ℕ}
    (hsel : ∀ k : ℕ, k ≠ 0 →
      ∃ A : Finset ℕ, A ⊆ range k ∧ k ≤ C * A.card ∧ Selectable B A) : False := by
  have hn (n : ℕ) : endpoint B n := by
    obtain ⟨w, hw⟩ := exact_window hB hsel n
    refine ⟨w,(hw _).mpr ⟨0,by simp⟩, fun z hz => ?_⟩
    obtain ⟨i,rfl⟩ := (hw z).mp hz
    by_cases h : i.val = n
    · exact Or.inl (congrArg Nat.cast h)
    · exact Or.inr ((hw _).mpr ⟨⟨i.val + 1,by omega⟩, (Nat.cast_succ i.val).symm⟩)
  have he : ∀ᶠ x in cofinite, endpoint B x :=
    hm.eventually_of_frequently (d_endpoint hB.defn) <| frequently_cofinite_iff_infinite.mpr <|
      Set.infinite_of_injective_forall_mem Nat.cast_injective hn
  have hi : Function.Injective (fun n : ℕ => -((n+1 : ℕ) : K)) :=
    fun _ _ e => Nat.succ.inj (Nat.cast_injective (neg_inj.mp e))
  obtain ⟨n,h⟩ := (hi.tendsto_cofinite.eventually he).exists
  obtain ⟨m,hmn⟩ := endpoint_nat hB h
  have hzero : ((m + (n + 1) : ℕ) : K) = 0 := by
    rw [Nat.cast_add, hmn, neg_add_cancel]
  exact (Nat.ne_of_gt (by omega : 0 < m + (n + 1))) (Nat.cast_eq_zero.mp hzero)

end MF.Expansion
