import HyperbolicPlane.Tube

/-! Decay and local Taylor estimates in the tube argument in §4. -/
noncomputable section
namespace HyperbolicPlane

/-- Every fixed inverse power of the tube angle μ is absorbed by one hyperbolic weight.
This bounds the three perturbation factors used in (4.4) uniformly at both ends. -/
theorem tube_polynomial_weight (n : ℕ) :
    ∃ C > (0 : ℝ), ∀ t : ℝ, (1+t^2)^n ≤ C*Real.cosh t := by
  let B : ℝ := (2*n).factorial
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨2*Real.exp 1*B,by positivity,fun t => ?_⟩
  have h := Real.pow_div_factorial_le_exp (1+|t|) (show 0 ≤ 1+|t| by positivity) (2*n)
  have he : (1+|t|)^(2*n) ≤ Real.exp (1+|t|)*B := (div_le_iff₀ hB).mp h
  have h₁ : 1+t^2 ≤ (1+|t|)^2 := by nlinarith [abs_nonneg t,sq_abs t]
  have ha := Real.cosh_eq |t|
  rw [Real.cosh_abs] at ha
  have h₂ : Real.exp |t| ≤ 2*Real.cosh t := by linarith [Real.exp_pos (-|t|)]
  calc
    _ ≤ ((1+|t|)^2)^n := pow_le_pow_left₀ (by positivity) h₁ n
    _ = (1+|t|)^(2*n) := (pow_mul ..).symm
    _ ≤ Real.exp (1+|t|)*B := he
    _ ≤ _ := by rw [Real.exp_add]; nlinarith [mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left h₂ (Real.exp_pos 1).le) hB.le]

/-- The bound on the second derivative of the inverse projection along the intervening
segment supplies the derivative difference used in (4.4). -/
theorem projection_change_of_segment (π : Ambient → Plane) (Z H : Surface) (p : Plane)
    (hZ : DifferentiableAt ℝ Z p) (hH : DifferentiableAt ℝ H p)
    {K₁ K₂ : ℝ} (hπ : ∀ z ∈ segment ℝ (Z p) (Z p + H p), DifferentiableAt ℝ π z)
    (hπ' : ∀ z ∈ segment ℝ (Z p) (Z p + H p), DifferentiableAt ℝ (fderiv ℝ π) z)
    (h₁ : ‖fderiv ℝ π (Z p + H p)‖ ≤ K₁)
    (h₂ : ∀ z ∈ segment ℝ (Z p) (Z p + H p), ‖fderiv ℝ (fderiv ℝ π) z‖ ≤ K₂) :
    ‖fderiv ℝ (π ∘ (Z+H) - π ∘ Z) p‖ ≤
      K₁*‖fderiv ℝ H p‖ + K₂*‖H p‖*‖fderiv ℝ Z p‖ := by
  apply projection_change_bound π Z H p hZ hH (hπ _ (left_mem_segment ..)) (hπ _ (right_mem_segment ..)) h₁
  simpa only [add_sub_cancel_left] using (convex_segment (Z p) (Z p+H p)).norm_image_sub_le_of_norm_fderiv_le
    hπ' h₂ (left_mem_segment ..) (right_mem_segment ..)

section
open Set Metric
variable {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- On a convex tube chart the variation of its derivative controls the nonlinear remainder
between any two parameters. -/
theorem tube_linear_approximation {Ψ : E → D} {S : Set E} (hS : Convex ℝ S)
    (L : E →L[ℝ] D) {c : NNReal} (hΨ : ∀ x ∈ S, DifferentiableAt ℝ Ψ x)
    (hvar : ∀ x ∈ S, ‖fderiv ℝ Ψ x - L‖ ≤ c) : ApproximatesLinearOn Ψ L S c := by
  apply LipschitzOnWith.approximatesLinearOn
  apply hS.lipschitzOnWith_of_nnnorm_fderiv_le (fun x hx => (hΨ x hx).sub L.differentiableAt)
  intro x hx
  change ‖fderiv ℝ (Ψ - ⇑L) x‖ ≤ (c:ℝ)
  rw [fderiv_sub (hΨ x hx) L.differentiableAt,L.fderiv]
  exact hvar x hx

/-- A conorm estimate for a square derivative gives an actual linear equivalence
with the corresponding bound on its inverse operator norm. -/
theorem equivalence_of_tube_lower [FiniteDimensional ℝ E] (T : E →L[ℝ] E) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ v, ‖v‖ ≤ B*‖T v‖) :
    ∃ L : E ≃L[ℝ] E, (L : E →L[ℝ] E) = T ∧ ‖(L.symm : E →L[ℝ] E)‖ ≤ B := by
  have hinj : Function.Injective T := by
    intro v w hw
    have hh := h (v-w)
    rw [map_sub,hw,sub_self,norm_zero,mul_zero] at hh
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)
  let L := (LinearEquiv.ofBijective T.toLinearMap ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
  refine ⟨L,rfl,ContinuousLinearMap.opNorm_le_bound _ hB (fun y => ?_)⟩
  have hh := h (L.symm y)
  change ‖L.symm y‖ ≤ B*‖L (L.symm y)‖ at hh
  simpa using hh

/-- A uniformly invertible central derivative supplies an ambient ball inside the image,
of radius (inverse norm reciprocal minus derivative variation) times the parameter radius. -/
theorem tube_closedBall_image [CompleteSpace E] {Ψ : E → D} (p : E) {r : ℝ}
    (hr : 0 ≤ r) (L : E ≃L[ℝ] D) {c : NNReal}
    (hΨ : ∀ x ∈ closedBall p r, DifferentiableAt ℝ Ψ x)
    (hv : ∀ x ∈ closedBall p r, ‖fderiv ℝ Ψ x - (L : E →L[ℝ] D)‖ ≤ c) :
    closedBall (Ψ p) ((‖(L.symm : D →L[ℝ] E)‖⁻¹-c)*r) ⊆ Ψ '' closedBall p r := by
  have h := tube_linear_approximation (convex_closedBall p r) (L : E →L[ℝ] D) hΨ hv
  exact h.surjOn_closedBall_of_nonlinearRightInverse L.toNonlinearRightInverse hr Subset.rfl

end
end HyperbolicPlane
