import HyperbolicPlane.TubeInverseBounds
import HyperbolicPlane.TubeBase
import HyperbolicPlane.TubePerturbation

/-! The projected perturbation on the actual variable-width tube, equation (4.4). -/
noncomputable section
open Set Metric
namespace HyperbolicPlane.Profiles

def tubePlane : V 4 →L[ℝ] Plane :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).prod (ContinuousLinearMap.proj 1)

private theorem tubePlane_norm : ‖tubePlane‖ ≤ 1 := by
  apply tubePlane.opNorm_le_bound zero_le_one
  intro v
  rw [one_mul]
  exact max_le (norm_le_pi_norm v 0) (norm_le_pi_norm v 1)

def tubeProjection (g : Geometry) (L N : ℕ) (δ : ℝ) : V 4 → Plane :=
  tubePlane ∘ tubeInverse g L N δ

theorem tube_weight_budget {a B C D : ℝ} (ha : 0 < a) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) :
    ∃ η > (0:ℝ), ∀ t : ℝ, let m := 1+t^2; let w := Real.cosh t
      η/w^2 ≤ a/(2*B)/m^2 ∧ 3*B*m*(η/w^2)+(3*B*m)^3*C*(η/w^2)*(D*w) ≤ 1/2 := by
  obtain ⟨Q,hQ,h⟩ := tube_polynomial_weight 3
  let S := (3*B+(3*B)^3*C*D)*Q
  have hS : 0 < S := by dsimp [S]; positivity
  let η := min (a/(2*B)/Q) ((1/2)/S)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  refine ⟨η,hη,fun t => ?_⟩
  let w := Real.cosh t
  let m := 1+t^2
  have hm : 1 ≤ m := by dsimp [m]; nlinarith [sq_nonneg t]
  have hw : 1 ≤ w := Real.one_le_cosh _
  have hw' : 0 < w := Real.cosh_pos _
  have hm' : 0 < m := zero_lt_one.trans_le hm
  have hm3 : m^3 ≤ Q*w := h t
  have hm2 := (pow_le_pow_right₀ hm (show 2 ≤ 3 by decide)).trans hm3
  have hm1 : m ≤ Q*w := by simpa using (pow_le_pow_right₀ hm (show 1 ≤ 3 by decide)).trans hm3
  have hη₁ : η*Q ≤ a/(2*B) := (le_div_iff₀ hQ).mp (min_le_left ..)
  have hη₂ : η*S ≤ 1/2 := (le_div_iff₀ hS).mp (min_le_right ..)
  have hww : w ≤ w^2 := by nlinarith [mul_nonneg hw'.le (sub_nonneg.mpr hw)]
  constructor
  · apply (div_le_div_iff₀ (sq_pos_of_pos hw') (sq_pos_of_pos hm')).mpr
    calc
      η*m^2 ≤ η*(Q*w) := mul_le_mul_of_nonneg_left hm2 hη.le
      _ = (η*Q)*w := by ring
      _ ≤ _ := mul_le_mul hη₁ hww hw'.le (by positivity)
  · change 3*B*m*(η/w^2)+(3*B*m)^3*C*(η/w^2)*(D*w) ≤ 1/2
    have h₁ : m/w^2 ≤ Q := (div_le_iff₀ (sq_pos_of_pos hw')).mpr (hm1.trans (mul_le_mul_of_nonneg_left hww hQ.le))
    have h₂ : m^3/w ≤ Q := (div_le_iff₀ hw').mpr hm3
    calc
      _ = (3*B*η)*(m/w^2) + ((3*B)^3*C*D*η)*(m^3/w) := by field_simp <;> ring
      _ ≤ (3*B*η)*Q + ((3*B)^3*C*D*η)*Q := add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
          (mul_le_mul_of_nonneg_left h₂ (by positivity))
      _ = η*S := by dsimp [S]; ring
      _ ≤ _ := hη₂

theorem RegularTube.projection_ball {g : Geometry} {L N : ℕ} {δ B C : ℝ} (R : RegularTube g L N δ B C)
    (hg : Admissible g.seed g.speed g.c g.E) (hδ : δ ≤ 1) (hB : 0 < B) (hC : 0 < C)
    {a : ℝ} (ha : 0 < a) (haδ : a ≤ δ/16) (haC : 2*B*C*a ≤ 1)
    {p : V 4} (hp : p ∈ tubeDomain (δ/4)) :
    let m := 1+(p 0)^2
    let ball := closedBall (tubeChart g L N p) (a/(2*B)/m^2)
    let π := tubeProjection g L N δ
    (∀ y ∈ ball, DifferentiableAt ℝ π y ∧ ‖fderiv ℝ π y‖ ≤ 3*B*m) ∧
    ∀ y ∈ ball, ∀ z ∈ ball, ‖fderiv ℝ π y-fderiv ℝ π z‖ ≤ (3*B*m)^3*C*‖y-z‖ := by
  let f := tubeInverse g L N δ
  obtain ⟨hb,hd⟩ := R.inverse_ball_bounds hg hδ hB hC ha haδ haC hp
  have hnorm (T : V 4 →L[ℝ] V 4) : ‖tubePlane.comp T‖ ≤ ‖T‖ := (tubePlane.opNorm_comp_le T).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right tubePlane_norm (norm_nonneg T))
  constructor
  · intro y hy
    have he := tubePlane.hasFDerivAt.comp y (hb y hy).1.hasFDerivAt
    exact ⟨he.differentiableAt,he.fderiv ▸ (hnorm _).trans (hb y hy).2⟩
  · intro y hy z hz
    change ‖fderiv ℝ (tubePlane ∘ f) y - fderiv ℝ (tubePlane ∘ f) z‖ ≤ _
    rw [(tubePlane.hasFDerivAt.comp y (hb y hy).1.hasFDerivAt).fderiv,
        (tubePlane.hasFDerivAt.comp z (hb z hz).1.hasFDerivAt).fderiv,← ContinuousLinearMap.comp_sub]
    exact (hnorm _).trans (hd y hy z hz)

/-- Insert the three physical estimates into the derivative of the projected difference.
The base parameter is in the quarter tube, so both evaluation points lie in one inverse ball. -/
theorem RegularTube.control_projection {g : Geometry} {L N : ℕ} {δ B C : ℝ} (R : RegularTube g L N δ B C)
    (hg : Admissible g.seed g.speed g.c g.E) (hδ : δ ≤ 1) (hB : 0 < B) (hC : 0 < C)
    {a : ℝ} (ha : 0 < a) (haδ : a ≤ δ/16) (haC : 2*B*C*a ≤ 1)
    (p : Plane) (hp : tubeParameter g L N p ∈ tubeDomain (δ/4)) (U : Plane → V 4) (hU : DifferentiableAt ℝ U p)
    {η D : ℝ} (hη : 0 < η) (hD : 0 < D)
    (hu : ‖U p‖+‖fderiv ℝ U p‖ ≤ η/Real.cosh p.1^2)
    (hz : ‖fderiv ℝ (tubeBase g L N) p‖ ≤ D*Real.cosh p.1)
    (hb : η/Real.cosh p.1^2 ≤ a/(2*B)/(1+p.1^2)^2)
    (hs : let m := 1+p.1^2; let w := Real.cosh p.1
      3*B*m*(η/w^2)+(3*B*m)^3*C*(η/w^2)*(D*w) ≤ 1/2) :
    let Z := tubeBase g L N
    let π := tubeProjection g L N δ
    let G := π ∘ (Z+U) - π ∘ Z
    DifferentiableAt ℝ π (Z p+U p) ∧ DifferentiableAt ℝ G p ∧ ‖fderiv ℝ G p‖ ≤ 1/2 := by
  let Z := tubeBase g L N
  let π := tubeProjection g L N δ
  let m := 1+p.1^2
  let w := Real.cosh p.1
  have hm : 0 < m := by dsimp [m]; positivity
  have hw : 0 < w := Real.cosh_pos _
  have h₁ : ‖U p‖ ≤ η/w^2 := by linarith only [hu,norm_nonneg (fderiv ℝ U p)]
  have h₂ : ‖fderiv ℝ U p‖ ≤ η/w^2 := by linarith only [hu,norm_nonneg (U p)]
  obtain ⟨hder,hvar⟩ := R.projection_ball hg hδ hB hC ha haδ haC hp
  let ball := closedBall (tubeChart g L N (tubeParameter g L N p)) (a/(2*B)/m^2)
  have h₀ : Z p ∈ ball := by rw [show Z p = _ from tubeBase_chart g hg L N p]; exact mem_closedBall_self (by positivity)
  have h₃ : Z p+U p ∈ ball := by
    change dist (Z p+U p) (tubeChart g L N (tubeParameter g L N p)) ≤ _
    rw [← tubeBase_chart g hg,dist_eq_norm]
    simpa only [show Z p+U p-tubeBase g L N p = U p by dsimp [Z]; abel] using h₁.trans hb
  have hdZ := (tubeBase_smooth g hg L N).differentiable (by simp) p
  have h₄ := hder _ h₀
  have h₅ := hder _ h₃
  refine ⟨h₅.1,(h₅.1.comp p (hdZ.add hU)).sub (h₄.1.comp p hdZ),?_⟩
  have he := projection_change_bound π Z U p hdZ hU h₄.1 h₅.1 h₅.2
    (by simpa only [add_sub_cancel_left] using hvar _ h₃ _ h₀)
  apply he.trans
  apply le_trans _ hs
  exact add_le_add (mul_le_mul_of_nonneg_left h₂ (by positivity))
    (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity)) hz (norm_nonneg _) (by positivity))

end HyperbolicPlane.Profiles
