import HyperbolicPlane.CompiledInverse

/-! Track the two orders of a rational linear differential operator
separately. In a row indexed by the map order j every actual tensor
derivative is checked to have total order at most q. -/
noncomputable section
open scoped ContDiff BigOperators Matrix
open Filter
namespace HyperbolicPlane.JetAlgebra.Order
open DifferentialInverse

def Coeff (Z : Region) (j : ℕ) (f : Surface → Scalar) := Nonempty (GuardedFormula Z j f)

def Small {j : ℕ} (q : ℕ) (t : Term j j) : Prop :=
  t.order.val.1.val + t.order.val.2.val ≤ q

def Row (Z : Region) (q j : ℕ) (f : LinearInput) : Prop :=
  ∃ L : GuardedLinear Z j f, ∀ t ∈ L.terms, Small q t

variable {Z : Region} {q j n m : ℕ}

namespace Coeff
variable {f g : Surface → Scalar}

theorem up (a : Coeff Z j f) (h : j ≤ n) : Coeff Z n f := ⟨a.some.promote h⟩

theorem const (Z : Region) (j : ℕ) (c : ℝ) : Coeff Z j (fun _ _ => c) :=
  ⟨⟨Formula.const j c,DenBound.one _ _⟩⟩

theorem add (a : Coeff Z j f) (b : Coeff Z j g) :
    Coeff Z j (fun F p => f F p + g F p) :=
  ⟨⟨a.some.toFormula.add b.some.toFormula,a.some.bound.mul b.some.bound⟩⟩

theorem mul (a : Coeff Z j f) (b : Coeff Z j g) :
    Coeff Z j (fun F p => f F p * g F p) :=
  ⟨⟨a.some.toFormula.mul b.some.toFormula,a.some.bound.mul b.some.bound⟩⟩

theorem sub (a : Coeff Z j f) (b : Coeff Z j g) :
    Coeff Z j (fun F p => f F p - g F p) :=
  ⟨⟨a.some.toFormula.sub b.some.toFormula,a.some.bound.mul b.some.bound⟩⟩

theorem inv (a : Coeff Z j f)
    (h : ∀ F p δ, 0 < δ → δ ≤ 1 → ContDiffAt ℝ ∞ F p → Z F p δ → δ ≤ |f F p|) :
    Coeff Z j (fun F p => (f F p)⁻¹) :=
  ⟨⟨a.some.toFormula.inv, DenBound.inverse a.some.toFormula a.some.bound h⟩⟩

theorem diff (a : Coeff Z j f) (i : Fin 2) :
    Coeff Z (j+1) (fun F => partialD i (f F)) :=
  ⟨⟨a.some.toFormula.diff i, a.some.bound.diff a.some.fraction i⟩⟩

theorem sum {ι : Type} (s : Finset ι) (f : ι → Surface → Scalar)
    (h : ∀ i ∈ s, Coeff Z j (f i)) : Coeff Z j (fun F p => ∑ i ∈ s, f i F p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const Z j 0
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (h i (by simp)).add (ih fun k hk => h k (by simp [hk]))

end Coeff

namespace Row
variable {f g : LinearInput}

theorem up (a : Row Z q j f) (hq : q ≤ m) (hj : j ≤ n) : Row Z m n f := by
  induction hj with
  | refl =>
    obtain ⟨L,hL⟩ := a
    exact ⟨L,fun t ht => (show _ ≤ q from hL t ht).trans hq⟩
  | step _ ih =>
    obtain ⟨L,hL⟩ := ih
    refine ⟨L.lift,fun t ht => ?_⟩
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    exact hL u hu

theorem input (Z : Region) (q j : ℕ) (k : Fin 3) : Row Z q j (fun _ h p => h p k) := by
  apply up (q := 0) (j := 0) _ (Nat.zero_le q) (Nat.zero_le j)
  refine ⟨⟨LinearFormula.input k,?_⟩,?_⟩
  · intro t ht
    simp only [LinearFormula.input, List.mem_singleton] at ht
    subst t
    exact DenBound.one Z 0
  · exact fun t _ => t.order.property

theorem add (a : Row Z q j f) (b : Row Z q j g) :
    Row Z q j (fun F h p => f F h p + g F h p) := by
  obtain ⟨A,ha⟩ := a
  obtain ⟨B,hb⟩ := b
  refine ⟨⟨A.toLinearFormula.add B.toLinearFormula,?_⟩,?_⟩
  · exact fun t ht => (List.mem_append.mp ht).elim (A.bound t) (B.bound t)
  · exact fun t ht => (List.mem_append.mp ht).elim (ha t) (hb t)

theorem smul {u : Surface → Scalar} (a : Coeff Z j u) (b : Row Z q j f) :
    Row Z q j (fun F h p => u F p * f F h p) := by
  obtain ⟨A⟩ := a
  obtain ⟨B,hb⟩ := b
  refine ⟨⟨LinearFormula.smul A.toFormula B.toLinearFormula,?_⟩,?_⟩
  · intro t ht
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ht
    exact A.bound.mul (B.bound w hw)
  · intro t ht
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ht
    exact hb w hw

theorem neg (a : Row Z q j f) : Row Z q j (fun F h p => - f F h p) := by
  simpa using smul (Coeff.const Z j (-1)) a

theorem sub (a : Row Z q j f) (b : Row Z q j g) :
    Row Z q j (fun F h p => f F h p - g F h p) := by
  simpa only [sub_eq_add_neg] using a.add b.neg

theorem diff (a : Row Z q j f) (i : Fin 2) :
    Row Z (q+1) (j+1) (fun F h => partialD i (f F h)) := by
  obtain ⟨A,ha⟩ := a
  refine ⟨⟨A.toLinearFormula.diff i,?_⟩,?_⟩
  · intro u hu
    obtain ⟨t,ht,hu⟩ := List.mem_flatMap.mp hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact (A.bound t ht).diff t.coeff i
    · exact (A.bound t ht).lift
  · intro u hu
    obtain ⟨t,ht,hu⟩ := List.mem_flatMap.mp hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    have ht' := ha t ht
    unfold Small at ht' ⊢
    rcases hu with rfl | rfl
    · exact Nat.le_step ht'
    · simp only [Term.differentiate,shiftOrder]
      split <;> simp <;> omega

theorem sum {ι : Type} (s : Finset ι) (f : ι → LinearInput)
    (h : ∀ i ∈ s, Row Z q j (f i)) : Row Z q j (fun F h p => ∑ i ∈ s, f i F h p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using smul (Coeff.const Z j 0) (input Z q j 0)
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (h i (by simp)).add (ih fun k hk => h k (by simp [hk]))

end Row
end HyperbolicPlane.JetAlgebra.Order
