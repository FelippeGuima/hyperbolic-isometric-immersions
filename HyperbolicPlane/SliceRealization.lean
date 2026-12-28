import HyperbolicPlane.CompactSlices

/-! The normalized limiting frame and its Cramer coefficients are actual members of
the finite-dimensional angular family, including the first time jet of the phase. -/
noncomputable section
open Real
open scoped ContDiff Matrix
namespace HyperbolicPlane.Profiles

def sliceOffset (g : Geometry) (cell : Cell) (t : ℝ) : V 4 :=
  (cosh (cellMidpoint cell))⁻¹ • splitD g t

def sliceAxis (g : Geometry) (cell : Cell) (i : Fin 2) (t : ℝ) : V 4 :=
  (radius g t / cosh (cellMidpoint cell)) •
    (if i=0 then frameDirection g.E t (g.speed*t) else framePerp g.E t (g.speed*t))

def actualSlice (g : Geometry) (cell : Cell) (t κ : ℝ) : AngularSlice :=
  ((switching g.seed cell t,bias g t),(deriv (switching g.seed cell) t,deriv (bias g) t),κ,
    ![seedY g.seed g.c t,deriv (seedY g.seed g.c) t,sliceOffset g cell t,deriv (sliceOffset g cell) t,
      sliceAxis g cell 0 t,sliceAxis g cell 1 t,deriv (sliceAxis g cell 0) t,deriv (sliceAxis g cell 1) t])

private theorem axis_growth (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (i : Fin 2) :
    ProfileGrowth 0 (fun cell (p : Plane) => sliceAxis g cell i p.1) := by
  have hf := parallel_frame_growth g.seed hg.2.1 hg.2.2.2.1
  have hr : ProfileGrowth 0 (fun cell (p : Plane) => radius g p.1 / cosh (cellMidpoint cell)) := by
    simpa only [div_eq_mul_inv] using ((radius_weights g hg hf).1.mul midpoint_inverse_growth)
  have h := rotation_growth g.speed
  fin_cases i
  · exact hr.smul (((h.component 0).smul (hf 0)).add ((h.component 1).smul (hf 1)))
  · have hneg := (ProfileGrowth.const (-1:ℝ)).mul (h.component 1)
    have h' := hr.smul ((hneg.smul (hf 0)).add ((h.component 0).smul (hf 1)))
    simpa [sliceAxis,framePerp] using h'

private theorem offset_growth (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) :
    ProfileGrowth 0 (fun cell (p : Plane) => sliceOffset g cell p.1) := by
  have hf := parallel_frame_growth g.seed hg.2.1 hg.2.2.2.1
  have H : ProfileGrowth 0 (fun _ (p : Plane) => splitD g p.1) :=
    (ProfileGrowth.const _).sub ((ProfileGrowth.coord hf (ProfileGrowth.const (g.c • e₁))).lift hf)
  exact (midpoint_inverse_growth.mono (by decide : (-1:ℤ) ≤ 0)).smul H

private theorem bias_profile (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) :
    ProfileGrowth 0 (fun _ (p : Plane) => bias g p.1) := by
  simpa only [funext (bias_eq_rotate g)] using (baseBias_growth g hg).rotate (-g.speed)

private theorem smooth_time {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Cell → ℝ → E} (hf : ProfileGrowth 0 (fun cell (p : Plane) => f cell p.1)) (c : Cell) :
    ContDiff ℝ ∞ (f c) := (hf.smooth c).comp (contDiff_id.prodMk contDiff_const :
      ContDiff ℝ ∞ (fun u : ℝ => (u,(0:ℝ))))

private theorem slice_tangent (g : Geometry) (cell : Cell) (t κ θ : ℝ) :
    let q := actualSlice g cell t κ
    q.tangent (q.angle g.seed.amplitude θ) = modelTangent g cell (t,θ) := by
  let G := inCell g cell
  change _ = (cosh (cellMidpoint cell))⁻¹ • (splitD G t+velocity G t θ)
  rw [velocity_eq_frameDirection]
  change _ = (cosh (cellMidpoint cell))⁻¹ • (splitD g t + radius g t • frameDirection g.E t
    (g.speed*t+profilePhase g.seed.amplitude (switching g.seed cell t) (bias g t) θ))
  ext j
  simp [AngularSlice.tangent,AngularSlice.angle,AngularSlice.column,actualSlice,sliceAxis,sliceOffset,
    frameDirection,framePerp,totalPhase,cos_add,sin_add,div_eq_mul_inv,G,inCell]
  <;> ring

private theorem slice_normal (g : Geometry) (cell : Cell) (t κ θ : ℝ) :
    let q := actualSlice g cell t κ
    q.normal (q.angle g.seed.amplitude θ) = (radius g t/cosh (cellMidpoint cell)) • angularPerp (inCell g cell) t θ := by
  change _ = (radius g t/cosh (cellMidpoint cell)) • framePerp g.E t
    (g.speed*t+profilePhase g.seed.amplitude (switching g.seed cell t) (bias g t) θ)
  ext j
  simp [AngularSlice.normal,AngularSlice.angle,AngularSlice.column,actualSlice,sliceAxis,angularPerp,
    frameDirection,framePerp,totalPhase,cos_add,sin_add,inCell]
  <;> ring

theorem actualSlice_frame (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (cell : Cell) (t κ θ : ℝ) :
    AngularSlice.frame g.seed.amplitude (actualSlice g cell t κ) θ = leadingFrame g cell t θ := by
  let Q := fun u => actualSlice g cell u κ
  let a := fun u => AngularSlice.angle g.seed.amplitude (Q u) θ
  let h := sliceAxis g cell
  let p := fun u => ((switching g.seed cell u,bias g u),θ)
  have hs := smooth_time (switching_growth g.seed) cell
  have hb := smooth_time (f := fun _ => bias g) (bias_profile g hg) cell
  have hp := (((hs.differentiable (by simp) t).hasDerivAt.prodMk
    (hb.differentiable (by simp) t).hasDerivAt).prodMk (hasDerivAt_const t θ))
  have ha : HasDerivAt a (AngularSlice.angleTime g.seed.amplitude (Q t) θ) t :=
    ((phase_param_smoothAt g.seed.amplitude_gt (p t) (hg.2.2.2.2 t).2).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hp
  have hD := smooth_time (offset_growth g hg) cell
  have hh (i) := smooth_time (axis_growth g hg i) cell
  have hd := (((hD.differentiable (by simp) t).hasDerivAt.add
    (ha.cos.fun_smul ((hh 0).differentiable (by simp) t).hasDerivAt)).add
    (ha.sin.fun_smul ((hh 1).differentiable (by simp) t).hasDerivAt)).deriv
  have he (u) : modelTangent g cell (u,θ) = sliceOffset g cell u+cos (a u) • h 0 u+sin (a u) • h 1 u :=
    (slice_tangent g cell u κ θ).symm
  ext i j
  fin_cases i
  · rfl
  · rfl
  · exact congrFun (slice_tangent g cell t κ θ) j
  · change ((Q t).tangentTime (a t) (AngularSlice.angleTime g.seed.amplitude (Q t) θ)) j =
      deriv (fun u => modelTangent g cell (u,θ)) t j
    rw [funext he]
    change _ = deriv ((sliceOffset g cell + fun u => cos (a u) • sliceAxis g cell 0 u) + fun u => sin (a u) • sliceAxis g cell 1 u) t j
    rw [hd]
    simp [AngularSlice.tangentTime,AngularSlice.normal,AngularSlice.column,Q,actualSlice,h]
    <;> ring

theorem actualSlice_coeff (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (cell : Cell) (t κ θ : ℝ) :
    AngularSlice.coeff g.seed.amplitude (actualSlice g cell t κ) θ = leadingRelation g cell t θ := by
  let q := actualSlice g cell t κ
  have hq : q.admissible := (hg.2.2.2.2 t).2
  unfold AngularSlice.coeff leadingRelation
  rw [actualSlice_frame g hg]
  apply congrArg (_ *ᵥ ·)
  apply congrArg Neg.neg
  change AngularSlice.angleFast g.seed.amplitude q θ • q.normal (q.angle g.seed.amplitude θ) = _
  rw [AngularSlice.angleFast_eq g.seed.amplitude_gt q hq,slice_normal,modelTangent_angle_deriv]
  have he : deriv (totalPhase (inCell g cell) t) θ = deriv (q.angle g.seed.amplitude) θ := deriv_const_add _
  rw [he,smul_smul,mul_comm]
  rfl

end HyperbolicPlane.Profiles
