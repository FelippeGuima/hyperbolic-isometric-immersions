import HyperbolicPlane.TubeInverse

/-! First derivative and derivative variation of the inverse tube on the ambient balls of §4. -/
noncomputable section
open Set Metric
namespace HyperbolicPlane.Profiles

private theorem inverse_difference {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S T : E ≃L[ℝ] E) :
    ‖(S.symm : E →L[ℝ] E) - (T.symm : E →L[ℝ] E)‖ ≤
      ‖(S.symm : E →L[ℝ] E)‖ * ‖(T : E →L[ℝ] E)-(S : E →L[ℝ] E)‖ * ‖(T.symm : E →L[ℝ] E)‖ := by
  let D := (T : E →L[ℝ] E)-(S : E →L[ℝ] E)
  have he : (S.symm : E →L[ℝ] E)-(T.symm : E →L[ℝ] E) =
      ((S.symm : E →L[ℝ] E).comp D).comp (T.symm : E →L[ℝ] E) := by
    ext v
    simp [D]
  rw [he]
  exact (((S.symm : E →L[ℝ] E).comp D).opNorm_comp_le _).trans
    (mul_le_mul_of_nonneg_right ((S.symm : E →L[ℝ] E).opNorm_comp_le D) (norm_nonneg _))

/-- On the controlled ambient ball the inverse has derivative O(μ⁻¹); its derivative
has Lipschitz constant O(μ⁻³). The latter follows by subtracting the inverse identities. -/
theorem RegularTube.inverse_ball_bounds {g : Geometry} {L N : ℕ} {δ B C : ℝ} (R : RegularTube g L N δ B C)
    (hg : Admissible g.seed g.speed g.c g.E) (hδ : δ ≤ 1) (hB : 0 < B) (hC : 0 < C)
    {a : ℝ} (ha : 0 < a) (haδ : a ≤ δ/16) (haC : 2*B*C*a ≤ 1)
    {p : V 4} (hp : p ∈ tubeDomain (δ/4)) :
    let m := 1+(p 0)^2
    let ball := closedBall (tubeChart g L N p) (a/(2*B)/m^2)
    let f := tubeInverse g L N δ
    (∀ y ∈ ball, DifferentiableAt ℝ f y ∧ ‖fderiv ℝ f y‖ ≤ 3*B*m) ∧
    ∀ y ∈ ball, ∀ z ∈ ball, ‖fderiv ℝ f y-fderiv ℝ f z‖ ≤ (3*B*m)^3*C*‖y-z‖ := by
  let m := 1+(p 0)^2
  let ball := closedBall (tubeChart g L N p) (a/(2*B)/m^2)
  let f := tubeInverse g L N δ
  have hm : 1 ≤ m := by dsimp [m]; nlinarith [sq_nonneg (p 0)]
  have hpositive : 0 < m := zero_lt_one.trans_le hm
  have point (y : V 4) (hy : y ∈ ball) : ∃ T : V 4 ≃L[ℝ] V 4,
      (T : V 4 →L[ℝ] V 4) = fderiv ℝ (tubeChart g L N) (f y) ∧ ‖(T.symm : V 4 →L[ℝ] V 4)‖ ≤ 3*B*m ∧
      HasFDerivAt f (T.symm : V 4 →L[ℝ] V 4) y := by
    obtain ⟨hx,hu,he⟩ := R.image_ball hg hδ hB hC ha haδ haC hp hy
    obtain ⟨T,ht,hb,hd⟩ := R.inverse_derivative hg hB hu
    rw [he] at hd
    have hclose : ‖f y-p‖ ≤ a/m := by simpa only [dist_eq_norm] using mem_closedBall.mp hx
    have hdiff : |f y 0-p 0| ≤ 1 := (norm_le_pi_norm (f y-p) 0).trans
      (hclose.trans ((div_le_self ha.le hm).trans (by linarith)))
    have hw := tube_width_comparable hdiff
    change 1+(f y 0)^2 ≤ 3*m at hw
    exact ⟨T,ht,hb.trans (by linarith only [mul_le_mul_of_nonneg_left hw hB.le]),hd⟩
  have hdiff (y : V 4) (hy : y ∈ ball) : DifferentiableAt ℝ f y ∧ ‖fderiv ℝ f y‖ ≤ 3*B*m := by
    obtain ⟨T,_,hT,hd⟩ := point y hy
    exact ⟨hd.differentiableAt,hd.fderiv ▸ hT⟩
  refine ⟨hdiff,fun y hy z hz => ?_⟩
  obtain ⟨S,hS,hs,dy⟩ := point y hy
  obtain ⟨T,hT,ht,dz⟩ := point z hz
  have hclose : ‖f z-f y‖ ≤ (3*B*m)*‖y-z‖ := by
    rw [norm_sub_rev y z]
    exact (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le (fun x hx => (hdiff x hx).1)
      (fun x hx => (hdiff x hx).2) hy hz
  have hmem := (R.image_ball hg hδ hB hC ha haδ haC hp hz).2.1
  have hw : δ/(1+(f z 0)^2) ≤ 1 := (div_le_self (by linarith) (by nlinarith [sq_nonneg (f z 0)])).trans hδ
  have hvar := R.variation (f z) (f y) (hmem.1.le.trans hw) (hmem.2.le.trans hw)
  have hvar' : ‖(T : V 4 →L[ℝ] V 4)-(S : V 4 →L[ℝ] V 4)‖ ≤ C*((3*B*m)*‖y-z‖) :=
    (hT ▸ hS ▸ hvar).trans (mul_le_mul_of_nonneg_left hclose hC.le)
  rw [dy.fderiv,dz.fderiv]
  calc
    _ ≤ _ := inverse_difference S T
    _ ≤ (3*B*m)*(C*((3*B*m)*‖y-z‖))*(3*B*m) :=
      mul_le_mul (mul_le_mul hs hvar' (norm_nonneg _) (by positivity)) ht (norm_nonneg _) (by positivity)
    _ = _ := by ring

end HyperbolicPlane.Profiles
