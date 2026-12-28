import HyperbolicPlane.GaussianDecay

/-! Centered domination for the actual integral kernel of (6.5). -/
noncomputable section
open MeasureTheory Complex Real
namespace HyperbolicPlane.Gaussian

def tailWeight (n : ℕ) (k : ℝ) (v : Plane) : ℝ :=
  (1+‖v‖)^n * Real.exp (k*‖v‖) * Real.exp (-(v.1^2+v.2^2)/4)

/-- All polynomial and linear exponential losses in the normalized integration
variable can be absorbed by half the Gaussian quadratic decay. -/
theorem tailWeight_integrable (n : ℕ) (k : ℝ) : Integrable (tailWeight n k) := by
  let C := (n:ℝ) + k
  have h := integrable_exp_neg_mul_sq (by norm_num : 0 < (1/8:ℝ))
  have hdom := (h.mul_prod h).const_mul (Real.exp (2*C^2))
  apply hdom.mono' (show Continuous (tailWeight n k) by unfold tailWeight; fun_prop).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro v
  have hp : (1+‖v‖)^n ≤ Real.exp ((n:ℝ)*‖v‖) := by
    rw [Real.exp_nat_mul]
    apply pow_le_pow_left₀ (by positivity)
    linarith [Real.add_one_le_exp ‖v‖]
  have hv : ‖v‖^2 ≤ v.1^2+v.2^2 := by
    rw [Prod.norm_def, Real.norm_eq_abs,Real.norm_eq_abs, max_def]
    split <;> nlinarith [sq_abs v.1,sq_abs v.2,sq_nonneg v.1,sq_nonneg v.2]
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ tailWeight n k v by unfold tailWeight; positivity)]
  unfold tailWeight
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le) (Real.exp_pos _).le).trans
  change _ ≤ Real.exp (2*C^2) * (Real.exp (-(1/8:ℝ)*v.1^2) * Real.exp (-(1/8:ℝ)*v.2^2))
  simp only [← Real.exp_add,Real.exp_le_exp]
  dsimp [C]
  nlinarith [sq_nonneg (‖v‖-4*((n:ℝ)+k))]

/-- Uniform bound for the actual scaled kernel; the normalized radius K may
be chosen as four on the disks used for the Taylor estimate. -/
theorem smoothingKernel_bound (b : ℕ) (H : Bivariate) :
    ∃ ρ > (0:ℝ), ∀ K : ℝ, 0 ≤ K → ∃ C > (0:ℝ), ∃ n : ℕ, ∀ N : ℕ, 0 < N → ∀ (p u : Plane) (z : ℂ × ℂ),
      let A := weight N p.1 ^ b
      ‖z.1-(p.1:ℂ)‖ < ρ → A*‖z.1-(p.1:ℂ)‖ ≤ K → A*‖z.2-(p.2:ℂ)‖ ≤ K →
      ‖smoothingKernel N b H z u‖ ≤ C*A^2 * tailWeight n 0 (A • (p-u)) := by
  obtain ⟨ρ,hρ,Hρ⟩ := normalized_scale_close_uniform b (by norm_num : (0:ℝ) < 1/8)
  refine ⟨ρ,hρ,fun K hK => ?_⟩
  obtain ⟨C,hC,n,HC⟩ := polynomial_complex_gaussian_decay H (show 0 ≤ 2*K by positivity)
  refine ⟨4*C,by positivity,n,?_⟩
  intro N hN p u z A hz h₁ h₂
  let S := inverseKernelScale N b z.1
  let a := S / (A:ℂ)
  let v := A • (p-u)
  have hA : 0 < A := by dsimp [A,weight]; positivity
  have hn : (A:ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have ha : ‖a-1‖ ≤ 1/8 := by
    simpa [a,S,A] using (Hρ N hN p.1 (z.1-(p.1:ℂ)) hz).le
  have hid : a*(A:ℂ) = S := div_mul_cancel₀ _ hn
  have hS : ‖S‖ ≤ 2*A := by
    rw [← hid,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hA]
    exact mul_le_mul_of_nonneg_right (normalized_scale_sector ha).2 hA.le
  have shift (w : ℂ) (x : ℝ) (h : A*‖w-(x:ℂ)‖ ≤ K) : ‖S*(w-x)‖ ≤ 2*K := by
    rw [norm_mul]
    linarith [mul_le_mul_of_nonneg_right hS (norm_nonneg (w-(x:ℂ)))]
  have split (w : ℂ) (x y : ℝ) :
      S*(w-y) = a*((A*(x-y):ℝ):ℂ) + S*(w-x) := by
    push_cast
    rw [← hid]
    ring
  have hbound := HC v.1 v.2 a (S*(z.1-p.1)) (S*(z.2-p.2)) ha (shift _ _ h₁) (shift _ _ h₂)
  unfold smoothingKernel
  change ‖S^2 * (JetStability.ceval H ![S*(z.1-u.1),S*(z.2-u.2)] * _)‖ ≤ _
  rw [norm_mul,norm_pow, split z.1 p.1 u.1,split z.2 p.2 u.2]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hS 2
  apply (mul_le_mul hsq hbound (norm_nonneg _) (sq_nonneg _)).trans_eq
  simp [v,tailWeight,Prod.norm_def,Real.norm_eq_abs]
  ring

end HyperbolicPlane.Gaussian
