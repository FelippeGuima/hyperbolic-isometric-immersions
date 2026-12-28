import HyperbolicSpace.Definitions
import HyperbolicPlane.Geometry

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! Gaussian polynomial reproduction at the origin in Section 6.1. -/

noncomputable section
open MeasureTheory MvPolynomial
open scoped BigOperators

namespace HyperbolicPlane.Gaussian

def gaussian (v : Plane) : ℝ := Real.exp (-(v.1 ^ 2 + v.2 ^ 2))

theorem atPoint_continuous (p : Bivariate) : Continuous (atPoint p) := by
  apply (MvPolynomial.continuous_eval p).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

private theorem one_moment_integrable (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n * Real.exp (-(x^2))) := by
  simpa using integrable_rpow_mul_exp_neg_mul_sq (b := 1) (s := (n : ℝ))
    (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- All bivariate polynomial moments are absolutely integrable for planar Lebesgue measure. -/
theorem polynomial_gaussian_integrable (p : Bivariate) :
    Integrable (fun v : Plane => atPoint p v * gaussian v) := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    have h := ((one_moment_integrable (d 0)).mul_prod (one_moment_integrable (d 1))).const_mul c
    convert h using 1
    funext v
    simp [atPoint, gaussian, eval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two,
      Real.exp_add, neg_add_rev]
    ring
  | add p q hp hq =>
    simpa [atPoint, add_mul] using hp.add hq

/-- Positive definite Gaussian pairing on the whole polynomial algebra. -/
def pairing (p q : Bivariate) := ∫ v : Plane, atPoint p v * atPoint q v * gaussian v

private theorem pair_integrable (p q : Bivariate) :
    Integrable (fun v : Plane => atPoint p v * atPoint q v * gaussian v) := by
  simpa [atPoint] using polynomial_gaussian_integrable (p*q)

theorem pairing_self_pos {p : Bivariate} (hp : p ≠ 0) : 0 < pairing p p := by
  have hex : ∃ v : Plane, atPoint p v ≠ 0 := by
    by_contra! h
    apply hp
    apply MvPolynomial.funext
    intro x
    have hx : ![x 0, x 1] = x := by ext i; fin_cases i <;> rfl
    simpa [atPoint, hx] using h (x 0,x 1)
  obtain ⟨v,hv⟩ := hex
  apply integral_pos_of_integrable_nonneg_nonzero (x := v)
  · exact ((atPoint_continuous p).mul (atPoint_continuous p)).mul
      (by unfold gaussian; fun_prop)
  · exact pair_integrable p p
  · exact fun u => mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le
  · exact mul_ne_zero (mul_ne_zero hv hv) (Real.exp_pos _).ne'

private theorem pairing_add_right (p q r : Bivariate) :
    pairing p (q+r) = pairing p q + pairing p r := by
  simp only [pairing, atPoint, map_add, mul_add, add_mul]
  exact integral_add (pair_integrable p q) (pair_integrable p r)

private theorem pairing_smul_right (p q : Bivariate) (a : ℝ) :
    pairing p (a • q) = a * pairing p q := by
  unfold pairing
  rw [← integral_const_mul]
  congr 1
  funext v
  simp [atPoint, smul_eval]; ring

private theorem pairing_comm (p q : Bivariate) : pairing p q = pairing q p := by
  unfold pairing
  simp_rw [mul_comm (atPoint p _) (atPoint q _)]

private abbrev Truncated (m : ℕ) := restrictTotalDegree (Fin 2) ℝ m

private def gaussianDual (m : ℕ) : Truncated m →ₗ[ℝ] Module.Dual ℝ (Truncated m) where
  toFun p := {
    toFun := fun q => pairing p q
    map_add' := fun q r => pairing_add_right p q r
    map_smul' := fun a q => pairing_smul_right p q a }
  map_add' p q := by
    ext r
    change pairing (p.val + q.val) r = pairing p r + pairing q r
    rw [pairing_comm _ r, pairing_add_right, pairing_comm r p, pairing_comm r q]
  map_smul' a p := by
    ext r
    change pairing (a • p.val) r = a * pairing p r
    rw [pairing_comm _ r, pairing_smul_right, pairing_comm r p]

private theorem gaussianDual_surjective (m : ℕ) : Function.Surjective (gaussianDual m) := by
  letI : FiniteDimensional ℝ (Truncated m) := inferInstanceAs
    (Module.Finite ℝ (restrictTotalDegree (Fin 2) ℝ m))
  letI : FiniteDimensional ℝ (Module.Dual ℝ (Truncated m)) := Subspace.instModuleDualFiniteDimensional
  have hdim : Module.finrank ℝ (Truncated m) = Module.finrank ℝ (Module.Dual ℝ (Truncated m)) :=
    (Subspace.dual_finrank_eq ..).symm
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro p hp
  have hz := congrArg (fun L : Module.Dual ℝ (Truncated m) => L p) hp
  change pairing p p = 0 at hz
  apply Subtype.ext
  by_contra hn
  exact (pairing_self_pos hn).ne' hz

/-- For each total degree there is a real polynomial of that degree bound whose Gaussian
kernel reproduces evaluation at the origin for every test polynomial of the same degree bound. -/
theorem exists_reproducing_kernel (m : ℕ) :
    ∃ H : Bivariate, H.totalDegree ≤ m ∧ ∀ B : Bivariate, B.totalDegree ≤ m →
      (∫ v : Plane, (atPoint H v * gaussian v) * atPoint B v) = atPoint B (0,0) := by
  let ev : Module.Dual ℝ (Truncated m) :=
    { toFun := fun p => atPoint p (0,0)
      map_add' := fun _ _ => by simp [atPoint]
      map_smul' := fun _ _ => by simp [atPoint, smul_eval] }
  obtain ⟨H,hH⟩ := gaussianDual_surjective m ev
  refine ⟨H.val, (mem_restrictTotalDegree _ _ _).mp H.property, fun B hB => ?_⟩
  let q : Truncated m := ⟨B, (mem_restrictTotalDegree _ _ _).mpr hB⟩
  have he := congrArg (fun L : Module.Dual ℝ (Truncated m) => L q) hH
  change pairing H B = atPoint B (0,0) at he
  simpa only [pairing, mul_right_comm] using he

end HyperbolicPlane.Gaussian
