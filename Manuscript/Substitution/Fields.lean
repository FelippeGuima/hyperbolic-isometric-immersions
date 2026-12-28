import Manuscript.Substitution.Estimates
import Manuscript.Relative.ScalarTame

/-! Smooth pointwise operations on the annulus with Cᵏ estimates. -/
noncomputable section
namespace Manuscript.Relative
open Set Hamilton
open scoped ContDiff

variable {a b : ℝ} {ψ : ℝ → ℝ}

def liftScalar (hψ : ContDiff ℝ ∞ ψ) (f : scalars a b) : scalars a b :=
  ⟨zeroExtend a b (ψ ∘ f.val),zeroExtend_scalar
    ⟨hψ.comp_contDiffOn (scalar_smooth f).1,
      fun p hp => congrArg ψ ((scalar_smooth f).2 p hp)⟩⟩

theorem liftScalar_apply (hψ : ContDiff ℝ ∞ ψ) (f : scalars a b) {p : Plane}
    (hp : p ∈ strip a b) : (liftScalar hψ f).val p = ψ (f.val p) :=
  zeroExtend_eq _ hp

def product (f g : scalars a b) : scalars a b :=
  ⟨fun p => f.val p * g.val p,mem_scalars.mpr
    ⟨⟨(scalar_smooth f).1.mul (scalar_smooth g).1,fun p hp =>
      congrArg₂ (· * ·) ((scalar_smooth f).2 p hp) ((scalar_smooth g).2 p hp)⟩,
      fun p hp => by rw [scalar_zero f p hp,zero_mul]⟩⟩

theorem product_bound (hab : a < b) (n : ℕ) (f g : scalars a b) :
    (scalarGrading hab).norm n (product f g) ≤
      2^n * (scalarGrading hab).norm n f * (scalarGrading hab).norm n g := by
  let P := (scalarGrading hab).norm
  have hf := (scalarGrading hab).bound n f
  have hg := (scalarGrading hab).bound n g
  refine Grading.upper.le ⟨mul_nonneg (mul_nonneg (by positivity) hf.1) hg.1,?_⟩
  intro j hj p hp
  apply (norm_iteratedFDerivWithin_mul_le (scalar_smooth f).1 (scalar_smooth g).1
    (strip_uniqueDiff hab) hp (n := j) (WithTop.coe_le_coe.mpr le_top)).trans
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * P n f * P n g := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hf.2 i (hi'.trans hj) p hp)
        (by positivity)) (hg.2 _ (by omega) p hp) (norm_nonneg _) (mul_nonneg (by positivity) hf.1)
    _ ≤ _ := by
      rw [← Finset.sum_mul,← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose]
      push_cast
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) hj) hf.1) hg.1

theorem value_le_grade (hab : a < b) (n : ℕ) (f : scalars a b) {p : Plane}
    (hp : p ∈ strip a b) : ‖f.val p‖ ≤ (scalarGrading hab).norm n f := by
  simpa only [norm_iteratedFDerivWithin_zero] using
    ((scalarGrading hab).bound n f).2 0 (Nat.zero_le _) p hp

theorem compact_jets (hψ : ContDiff ℝ ∞ ψ) (R : ℝ) (n : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ x : ℝ, ‖x‖ ≤ R → ∀ i ≤ n, ‖iteratedFDeriv ℝ i ψ x‖ ≤ C := by
  have h (i : ℕ) := isCompact_Icc (a := -R) (b := R) |>.exists_bound_of_continuousOn
    (hψ.continuous_iteratedFDeriv (m := i) (WithTop.coe_le_coe.mpr le_top)).continuousOn
  choose A ha using h
  refine ⟨(∑ i ∈ Finset.range (n+1), |A i|)+1,le_add_of_nonneg_left (by positivity),?_⟩
  intro x hx i hi
  exact (ha i x (abs_le.mp hx)).trans ((le_abs_self _).trans
    ((Finset.single_le_sum (f := fun j => |A j|) (fun j _ => abs_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans (le_add_of_nonneg_right zero_le_one)))

theorem liftScalar_bound (hab : a < b) (hψ : ContDiff ℝ ∞ ψ) {m : ℕ}
    (h : ChainBounds (scalarGrading hab).norm m) {R : ℝ} (hR : 1 ≤ R) (n : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ f : scalars a b, (scalarGrading hab).norm m f ≤ R →
      (scalarGrading hab).norm n (liftScalar hψ f) ≤
        C * (1 + (scalarGrading hab).norm (n+m) f) := by
  obtain ⟨B,hB,hb⟩ := h R hR n
  obtain ⟨A,hA,ha⟩ := compact_jets hψ R n
  have hj : (1:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hC := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hj hA) hB
  refine ⟨_,hC,fun f hf => ?_⟩
  obtain ⟨D,hD,h₁,h₂⟩ := hb f hf
  refine Grading.upper.le ⟨mul_nonneg (zero_le_one.trans hC)
    (add_nonneg zero_le_one (apply_nonneg _ _)),?_⟩
  intro j hj' p hp
  have eq : EqOn (liftScalar hψ f).val (ψ ∘ f.val) (strip a b) :=
    fun _ hq => liftScalar_apply hψ f hq
  rw [iteratedFDerivWithin_congr eq hp]
  apply (norm_iteratedFDerivWithin_comp_le hψ.contDiffOn (scalar_smooth f).1
    (WithTop.coe_le_coe.mpr le_top) uniqueDiffOn_univ (strip_uniqueDiff hab)
    (mapsTo_univ _ _) hp (C := A) (D := D) (n := j) (fun i hi => by
      rw [iteratedFDerivWithin_univ]
      exact ha _ ((value_le_grade hab _ f hp).trans hf) i (hi.trans hj'))
    (fun i hi hi' => (((scalarGrading hab).bound i f).2 i le_rfl p hp).trans
      (h₂ i hi (hi'.trans hj')))).trans
  rw [mul_assoc _ B]
  exact mul_le_mul (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.factorial_le hj') (zero_le_one.trans hA))
    ((pow_le_pow_right₀ hD hj').trans h₁)
    (pow_nonneg (zero_le_one.trans hD) _) (mul_nonneg (by positivity) (zero_le_one.trans hA))

end Manuscript.Relative
