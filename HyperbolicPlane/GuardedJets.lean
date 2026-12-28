import HyperbolicSpace.Definitions
import HyperbolicPlane.LinearCompiler

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! Denominator bounds throughout the rational formula and tensor-operator compiler. -/
noncomputable section
open scoped ContDiff BigOperators Matrix
open MvPolynomial
namespace HyperbolicPlane.JetAlgebra
open DifferentialInverse (Scalar)

/-- On a region with scale 0<δ≤1, this polynomial has absolute value at least δᵉ
for one fixed natural e. The exponent precedes the map, point and scale. -/
def DenBound (Z : Region) {j : ℕ} (P : Polynomial j) : Prop :=
  ∃ e : ℕ, ∀ F p (δ : ℝ), 0 < δ → δ ≤ 1 → ContDiffAt ℝ ∞ F p → Z F p δ → δ^e ≤ |value P F p|

theorem DenBound.one (Z : Region) (j : ℕ) : DenBound Z (1 : Polynomial j) :=
  ⟨0, fun _ _ _ _ _ _ _ => by simp [value]⟩

theorem DenBound.mul {Z : Region} {j : ℕ} {P Q : Polynomial j} (hP : DenBound Z P) (hQ : DenBound Z Q) :
    DenBound Z (P*Q) := by
  obtain ⟨e,he⟩ := hP
  obtain ⟨f,hf⟩ := hQ
  refine ⟨e+f, fun F p δ hδ h1 hF hZ => ?_⟩
  rw [pow_add, value_mul, abs_mul]
  gcongr
  · exact he F p δ hδ h1 hF hZ
  · exact hf F p δ hδ h1 hF hZ

theorem DenBound.lift {Z : Region} {j : ℕ} {P : Polynomial j} (hP : DenBound Z P) :
    DenBound Z (rename liftVar P) := by simpa only [DenBound, value_lift] using hP

theorem DenBound.diff {Z : Region} {j : ℕ} (r : Fraction j) (hP : DenBound Z r.den) (i : Fin 2) :
    DenBound Z (r.derivative i).den := by
  simpa only [Fraction.derivative, sq] using hP.lift.mul hP.lift

theorem DenBound.inverse {Z : Region} {j : ℕ} {f : Surface → Scalar} (a : Formula j f)
    (hd : DenBound Z a.fraction.den)
    (hval : ∀ F p δ, 0 < δ → δ ≤ 1 → ContDiffAt ℝ ∞ F p → Z F p δ → δ ≤ |f F p|) :
    DenBound Z a.inv.fraction.den := by
  obtain ⟨e,he⟩ := hd
  have hn : DenBound Z a.fraction.num := by
    refine ⟨1+e, fun F p δ hδ h1 hF hZ => ?_⟩
    have hden := he F p δ hδ h1 hF hZ
    have hne : value a.fraction.den F p ≠ 0 := abs_pos.mp ((pow_pos hδ e).trans_le hden)
    have hv := hval F p δ hδ h1 hF hZ
    rw [← a.correct F p (contDiffAt_infty.mp hF j) hne, Fraction.run, abs_div,
      le_div_iff₀ (abs_pos.mpr hne)] at hv
    rw [pow_add, pow_one]
    exact (mul_le_mul_of_nonneg_left hden hδ.le).trans hv
  exact hn.mul ⟨e,he⟩

structure GuardedFormula (Z : Region) (j : ℕ) (f : Surface → Scalar) extends Formula j f where
  bound : DenBound Z fraction.den

structure GuardedLinear (Z : Region) (j : ℕ) (f : LinearInput) extends LinearFormula j f where
  bound : ∀ t ∈ terms, DenBound Z t.coeff.den

def GuardedFormula.lift {Z : Region} {j : ℕ} {f : Surface → Scalar} (a : GuardedFormula Z j f) :
    GuardedFormula Z (j+1) f := ⟨a.toFormula.lift, a.bound.lift⟩

def GuardedLinear.lift {Z : Region} {j : ℕ} {f : LinearInput} (a : GuardedLinear Z j f) :
    GuardedLinear Z (j+1) f := by
  refine ⟨a.toLinearFormula.lift,?_⟩
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact (a.bound u hu).lift

def GuardedFormula.promote {Z : Region} {j n : ℕ} {f : Surface → Scalar} (a : GuardedFormula Z j f) (hn : j ≤ n) :
    GuardedFormula Z n f := Nat.leRecOn (C := fun m => GuardedFormula Z m f) hn (fun b => b.lift) a

def GuardedLinear.promote {Z : Region} {j n : ℕ} {f : LinearInput} (a : GuardedLinear Z j f) (hn : j ≤ n) :
    GuardedLinear Z n f := Nat.leRecOn (C := fun m => GuardedLinear Z m f) hn (fun b => b.lift) a

/-- Order is hidden at intermediate stages and chosen before inputs. -/
def HasFormula (Z : Region) (f : Surface → Scalar) : Prop := ∃ j, Nonempty (GuardedFormula Z j f)
def HasLinear (Z : Region) (f : LinearInput) : Prop := ∃ j, Nonempty (GuardedLinear Z j f)

theorem HasFormula.const (Z : Region) (c : ℝ) : HasFormula Z (fun _ _ => c) :=
  ⟨0, ⟨⟨Formula.const 0 c, DenBound.one Z 0⟩⟩⟩

theorem HasFormula.add {Z : Region} {f g : Surface → Scalar} (a : HasFormula Z f) (b : HasFormula Z g) :
    HasFormula Z (fun F p => f F p + g F p) := by
  obtain ⟨j,⟨a⟩⟩ := a
  obtain ⟨k,⟨b⟩⟩ := b
  let u := a.promote (Nat.le_max_left j k)
  let v := b.promote (Nat.le_max_right j k)
  exact ⟨max j k, ⟨⟨u.toFormula.add v.toFormula, u.bound.mul v.bound⟩⟩⟩

theorem HasFormula.mul {Z : Region} {f g : Surface → Scalar} (a : HasFormula Z f) (b : HasFormula Z g) :
    HasFormula Z (fun F p => f F p * g F p) := by
  obtain ⟨j,⟨a⟩⟩ := a
  obtain ⟨k,⟨b⟩⟩ := b
  let u := a.promote (Nat.le_max_left j k)
  let v := b.promote (Nat.le_max_right j k)
  exact ⟨max j k, ⟨⟨u.toFormula.mul v.toFormula, u.bound.mul v.bound⟩⟩⟩

theorem HasFormula.neg {Z : Region} {f : Surface → Scalar} (a : HasFormula Z f) :
    HasFormula Z (fun F p => -f F p) := by
  obtain ⟨j,⟨a⟩⟩ := a
  exact ⟨j,⟨⟨a.toFormula.neg,a.bound⟩⟩⟩

theorem HasFormula.sub {Z : Region} {f g : Surface → Scalar} (a : HasFormula Z f) (b : HasFormula Z g) :
    HasFormula Z (fun F p => f F p - g F p) := by simpa only [sub_eq_add_neg] using a.add b.neg

theorem HasFormula.inv {Z : Region} {f : Surface → Scalar} (a : HasFormula Z f)
    (hval : ∀ F p δ, 0 < δ → δ ≤ 1 → ContDiffAt ℝ ∞ F p → Z F p δ → δ ≤ |f F p|) :
    HasFormula Z (fun F p => (f F p)⁻¹) := by
  obtain ⟨j,⟨a⟩⟩ := a
  exact ⟨j,⟨⟨a.toFormula.inv, DenBound.inverse a.toFormula a.bound hval⟩⟩⟩

theorem HasFormula.diff {Z : Region} {f : Surface → Scalar} (a : HasFormula Z f) (i : Fin 2) :
    HasFormula Z (fun F => partialD i (f F)) := by
  obtain ⟨j,⟨a⟩⟩ := a
  exact ⟨j+1,⟨⟨a.toFormula.diff i, a.bound.diff a.fraction i⟩⟩⟩

theorem HasFormula.sum {Z : Region} {ι : Type} (s : Finset ι) (f : ι → Surface → Scalar)
    (hf : ∀ i ∈ s, HasFormula Z (f i)) : HasFormula Z (fun F p => ∑ i ∈ s, f i F p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasFormula.const Z 0
  | insert u s hu ih =>
    simpa only [Finset.sum_insert hu] using (hf u (by simp)).add (ih (fun i hi => hf i (by simp [hi])))

theorem HasLinear.input (Z : Region) (k : Fin 3) : HasLinear Z (fun _ h p => h p k) := by
  refine ⟨0,⟨⟨LinearFormula.input k, ?_⟩⟩⟩
  intro t ht
  simp only [LinearFormula.input, List.mem_singleton] at ht
  subst t; exact DenBound.one Z 0

theorem HasLinear.add {Z : Region} {f g : LinearInput} (a : HasLinear Z f) (b : HasLinear Z g) :
    HasLinear Z (fun F h p => f F h p + g F h p) := by
  obtain ⟨j,⟨a⟩⟩ := a
  obtain ⟨k,⟨b⟩⟩ := b
  let u := a.promote (Nat.le_max_left j k)
  let v := b.promote (Nat.le_max_right j k)
  refine ⟨max j k,⟨⟨u.toLinearFormula.add v.toLinearFormula,?_⟩⟩⟩
  intro t ht
  exact (List.mem_append.mp ht).elim (u.bound t) (v.bound t)

theorem HasLinear.smul {Z : Region} {f : Surface → Scalar} {g : LinearInput}
    (a : HasFormula Z f) (b : HasLinear Z g) : HasLinear Z (fun F h p => f F p * g F h p) := by
  obtain ⟨j,⟨a⟩⟩ := a
  obtain ⟨k,⟨b⟩⟩ := b
  let u := a.promote (Nat.le_max_left j k)
  let v := b.promote (Nat.le_max_right j k)
  refine ⟨max j k,⟨⟨LinearFormula.smul u.toFormula v.toLinearFormula,?_⟩⟩⟩
  intro t ht
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ht
  exact u.bound.mul (v.bound w hw)

theorem HasLinear.neg {Z : Region} {f : LinearInput} (a : HasLinear Z f) :
    HasLinear Z (fun F h p => -f F h p) := by
  simpa using HasLinear.smul (HasFormula.const Z (-1)) a

theorem HasLinear.sub {Z : Region} {f g : LinearInput} (a : HasLinear Z f) (b : HasLinear Z g) :
    HasLinear Z (fun F h p => f F h p - g F h p) := by simpa only [sub_eq_add_neg] using a.add b.neg

theorem HasLinear.diff {Z : Region} {f : LinearInput} (a : HasLinear Z f) (i : Fin 2) :
    HasLinear Z (fun F h => partialD i (f F h)) := by
  obtain ⟨j,⟨a⟩⟩ := a
  refine ⟨j+1, ⟨⟨a.toLinearFormula.diff i, ?_⟩⟩⟩
  intro u hu
  obtain ⟨t,ht,hu⟩ := List.mem_flatMap.mp hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl
  · exact (a.bound t ht).diff t.coeff i
  · exact (a.bound t ht).lift

theorem HasLinear.sum {Z : Region} {ι : Type} (s : Finset ι) (f : ι → LinearInput)
    (hf : ∀ i ∈ s, HasLinear Z (f i)) : HasLinear Z (fun F h p => ∑ i ∈ s, f i F h p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using HasLinear.smul (HasFormula.const Z 0) (HasLinear.input Z 0)
  | insert u s hu ih =>
    simpa only [Finset.sum_insert hu] using (hf u (by simp)).add (ih (fun i hi => hf i (by simp [hi])))

end HyperbolicPlane.JetAlgebra
