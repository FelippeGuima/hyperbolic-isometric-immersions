import HyperbolicPlane.TwistSpeed
import HyperbolicPlane.FastTangents
import HyperbolicPlane.TubeCoframe

/-! The transported quarter turn and the leading normal components in equation (5.3). -/
noncomputable section
open Real
open scoped ContDiff Matrix
namespace HyperbolicPlane.Profiles

def frameDirection (E : Frame) (t a : ℝ) : V 4 := cos a • E t 0 + sin a • E t 1
def framePerp (E : Frame) (t a : ℝ) : V 4 := (-sin a) • E t 0 + cos a • E t 1

def angularPerp (g : Geometry) (t θ : ℝ) : V 4 := framePerp g.E t (totalPhase g t θ)

theorem velocity_eq_frameDirection (g : Geometry) (t θ : ℝ) :
    velocity g t θ = radius g t • frameDirection g.E t (totalPhase g t θ) := by
  simp [velocity,totalPhase,reparametrized_eq_phase,frameDirection,liftVec,rotate,cos_add,sin_add]

private theorem dot_add_l (v w z : V 4) : dot (v+w) z = dot v z + dot w z := add_dotProduct ..
private theorem dot_add_r (v w z : V 4) : dot v (w+z) = dot v w + dot v z := dotProduct_add ..
private theorem dot_mul_l (v w : V 4) (r : ℝ) : dot (r • v) w = r*dot v w := smul_dotProduct ..
private theorem dot_mul_r (v w : V 4) (r : ℝ) : dot v (r • w) = r*dot v w := dotProduct_smul ..

theorem framePerp_pairings {s : Seed} {c : ℝ} {E : Frame} (hf : ParallelFrame s c E) (t a : ℝ) :
    dot (framePerp E t a) (framePerp E t a) = 1 ∧
    dot (framePerp E t a) (frameDirection E t a) = 0 ∧
    dot (framePerp E t a) (seedY s c t) = 0 ∧
    dot (framePerp E t a) (deriv (seedY s c) t) = 0 ∧
    ∀ i, dot (framePerp E t a) (deriv (fun u => E u i) t) = 0 := by
  have hy (i) := (hf.2 t i i).2.1
  have hc (i) := (hf.2 t i i).2.2.1
  have hd (i j) := (hf.2 t i j).2.2.2
  simp only [framePerp,frameDirection,dot_add_l,dot_add_r,dot_mul_l,dot_mul_r,(hf.2 t _ _).1,hy,hc,hd]
  norm_num
  constructor
  · nlinarith only [sin_sq_add_cos_sq a]
  · ring

theorem framePerp_splitD {g : Geometry} (hf : ParallelFrame g.seed g.c g.E) (t a : ℝ) :
    dot (framePerp g.E t a) (splitD g t) = 0 := by
  have h (i : Fin 2) : dot (g.E t i) (splitD g t) = 0 := by
    change g.E t i ⬝ᵥ (g.c • e₁ - projectedV g t) = 0
    rw [dotProduct_sub]
    change dot (g.E t i) (g.c • e₁) - dot (g.E t i) (projectedV g t) = 0
    fin_cases i <;> simp [projectedV,liftVec,coordinates,dot_add_r,dot_mul_r,(hf.2 t _ _).1]
  simp only [framePerp,dot_add_l,dot_mul_l,h,mul_zero,add_zero]

theorem angularPerp_model_pairings (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (cell : Cell) (p : Plane) :
    let e := angularPerp (inCell g cell) p.1 p.2
    dot e e = 1 ∧ dot e (seedY g.seed g.c p.1) = 0 ∧
    dot e (modelTangent g cell p) = 0 ∧ dot e (deriv (seedY g.seed g.c) p.1) = 0 := by
  let G := inCell g cell
  have H := framePerp_pairings (E := G.E) hg.2.2.2.1 p.1 (totalPhase G p.1 p.2)
  refine ⟨H.1,H.2.2.1,?_,H.2.2.2.1⟩
  change dot (framePerp G.E p.1 (totalPhase G p.1 p.2)) ((cosh (cellMidpoint cell))⁻¹ • fullX G p.1 p.2) = _
  rw [dot_mul_r,fullX,dot_add_r,framePerp_splitD (g := G) hg.2.2.2.1,velocity_eq_frameDirection,dot_mul_r,H.2.1]
  ring

theorem totalPhase_time_smooth (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (θ : ℝ) :
    ContDiff ℝ ∞ (fun t => totalPhase g t θ) := by
  let I := fun t : ℝ => (t,(0:ℝ))
  have hI : ContDiff ℝ ∞ I := contDiff_id.prodMk contDiff_const
  have hs : ContDiff ℝ ∞ (switching g.seed g.cell) := ((switching_growth g.seed).smooth g.cell).comp hI
  have he : ContDiff ℝ ∞ (bias g) := by
    have h := (((baseBias_growth g hg).rotate (-g.speed)).smooth g.cell).comp hI
    simpa only [funext (bias_eq_rotate g)] using h
  apply (contDiff_const.mul contDiff_id).add
  apply contDiff_iff_contDiffAt.mpr
  intro t
  let params := fun u => ((switching g.seed g.cell u,bias g u),θ)
  change ContDiffAt ℝ ∞ (phaseFn g.seed.amplitude ∘ params) t
  exact (phase_param_smoothAt g.seed.amplitude_gt (params t) (hg.2.2.2.2 t).2).comp t
    ((hs.prodMk he).prodMk contDiff_const).contDiffAt

theorem totalPhase_angle_analytic (g : Geometry) (t θ : ℝ) : AnalyticAt ℝ (totalPhase g t) θ :=
  analyticAt_const.add (profilePhase_analytic ..)

private theorem frameDirection_time {s : Seed} {c : ℝ} {E : Frame} (hf : ParallelFrame s c E)
    {f : ℝ → ℝ} {t f' : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun u => frameDirection E u (f u))
      (f' • framePerp E t (f t) + cos (f t) • deriv (fun u => E u 0) t +
        sin (f t) • deriv (fun u => E u 1) t) t := by
  have hd := (h.cos.fun_smul ((hf.1 0).differentiable (by simp) t).hasDerivAt).add
    (h.sin.fun_smul ((hf.1 1).differentiable (by simp) t).hasDerivAt)
  convert hd using 1
  simp [framePerp,smul_add,smul_smul,mul_comm]
  abel

private theorem frameDirection_angle {E : Frame} {t θ f' : ℝ} {f : ℝ → ℝ} (h : HasDerivAt f f' θ) :
    HasDerivAt (fun z => frameDirection E t (f z)) (f' • framePerp E t (f θ)) θ := by
  convert (h.cos.smul_const (E t 0)).add (h.sin.smul_const (E t 1)) using 1
  simp [framePerp,smul_add,smul_smul,mul_comm]

private theorem split_and_radius_smooth (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) :
    ContDiff ℝ ∞ (splitD g) ∧ ContDiff ℝ ∞ (radius g) := by
  have hf := parallel_frame_growth g.seed hg.2.1 hg.2.2.2.1
  have hp := (ProfileGrowth.coord hf (ProfileGrowth.const (g.c • e₁))).lift hf
  have hI : ContDiff ℝ ∞ (fun t : ℝ => (t,(0:ℝ))) := contDiff_id.prodMk contDiff_const
  have hD : ProfileGrowth 0 (fun _ (p : Plane) => splitD g p.1) := (ProfileGrowth.const _).sub hp
  have h₁ := (hD.smooth g.cell).comp hI
  have h₂ := ((radius_weights g hg hf).1.smooth g.cell).comp hI
  exact ⟨h₁,h₂⟩

/-- The angular derivative of the normalized model tangent is already normal. -/
theorem modelTangent_angle_deriv (g : Geometry) (cell : Cell) (t θ : ℝ) :
    let G := inCell g cell
    deriv (fun z => modelTangent g cell (t,z)) θ =
      (radius G t/cosh (cellMidpoint cell)*deriv (totalPhase G t) θ) • angularPerp G t θ := by
  let G := inCell g cell
  have h := frameDirection_angle (E := G.E) (t := t) (totalPhase_angle_analytic G t θ).differentiableAt.hasDerivAt
  have hd := ((h.const_smul (radius G t)).const_add (splitD G t)).const_smul (cosh (cellMidpoint cell))⁻¹
  have he (z : ℝ) : modelTangent g cell (t,z) = (cosh (cellMidpoint cell))⁻¹ •
      (splitD G t + radius G t • frameDirection G.E t (totalPhase G t z)) := by
    change (cosh (cellMidpoint cell))⁻¹ • (splitD G t + velocity G t z) = _; rw [velocity_eq_frameDirection]
  have hval := hd.deriv
  simp only [Pi.smul_apply,Pi.add_apply] at hval
  dsimp only
  rw [funext he]
  erw [hval]
  simp only [G,smul_smul,angularPerp,div_eq_inv_mul,mul_assoc]

/-- The large signed component of the time derivative of the model tangent, equation (5.3). -/
theorem modelTangent_time_pair (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (cell : Cell) (t θ : ℝ) :
    let G := inCell g cell
    dot (angularPerp G t θ) (deriv (fun u => modelTangent g cell (u,θ)) t) =
      (radius G t/cosh (cellMidpoint cell))*deriv (fun u => totalPhase G u θ) t +
        dot (angularPerp G t θ) (deriv (splitD G) t)/cosh (cellMidpoint cell) := by
  let G := inCell g cell
  obtain ⟨hD,hR⟩ := split_and_radius_smooth G hg
  have hφ := (totalPhase_time_smooth G hg θ).differentiable (by simp) t
  have hd := (((hD.differentiable (by simp) t).hasDerivAt).fun_add
    (((hR.differentiable (by simp) t).hasDerivAt).fun_smul (frameDirection_time (E := G.E) hg.2.2.2.1 hφ.hasDerivAt))).const_smul
    (cosh (cellMidpoint cell))⁻¹
  have he (u : ℝ) : modelTangent g cell (u,θ) = (cosh (cellMidpoint cell))⁻¹ •
      (splitD G u + radius G u • frameDirection G.E u (totalPhase G u θ)) := by
    change (cosh (cellMidpoint cell))⁻¹ • (splitD G u + velocity G u θ) = _; rw [velocity_eq_frameDirection]
  have hval := hd.deriv
  simp only [Pi.smul_apply,Pi.add_apply] at hval
  dsimp only
  rw [funext he]
  erw [hval]
  have H := framePerp_pairings (E := G.E) hg.2.2.2.1 t (totalPhase G t θ)
  simp only [show inCell g cell = G from rfl]
  simp only [angularPerp,dot_mul_r,dot_add_r,H.1,H.2.1,H.2.2.2.2,mul_zero,mul_one,add_zero,div_eq_inv_mul]
  ring

end HyperbolicPlane.Profiles
