import HyperbolicPlane.RotationMargin

/-! The volume of the limiting frame of §5.1, expressed in the parallel normal basis. -/
noncomputable section
open Real
open scoped ContDiff Matrix
namespace HyperbolicPlane.Profiles

private theorem det_triangular_pair (X : Matrix (Fin 4) (Fin 4) ℝ)
    (h₀ : X 0 3 = 0) (h₁ : X 1 3 = 0) (h₂ : X 2 3 = 0) (ha : X 0 2 = 0) (hb : X 1 2 = 0) :
    X.det = (X 0 0*X 1 1-X 0 1*X 1 0)*X 2 2*X 3 3 := by
  rw [Matrix.det_succ_column X 3,Fin.sum_univ_four,h₀,h₁,h₂]
  simp only [mul_zero,zero_mul,zero_add,Matrix.det_fin_three,Matrix.submatrix_apply]
  change (-1:ℝ)^6 * X 3 3 * (X 0 0*X 1 1*X 2 2-X 0 0*X 1 2*X 2 1-X 0 1*X 1 0*X 2 2+
    X 0 1*X 1 2*X 2 0+X 0 2*X 1 0*X 2 1-X 0 2*X 1 1*X 2 0) = _
  rw [ha,hb]; ring

/-- Square of the signed frame volume, when two orthonormal normal directions
complete the seed tangent and its curvature. -/
theorem transverse_det_sq (Y C U W e n : V 4)
    (hg : (gramPair Y C).det ≠ 0) (hYe : dot Y e = 0) (hCe : dot C e = 0) (hYn : dot Y n = 0) (hCn : dot C n = 0)
    (hee : dot e e = 1) (hnn : dot n n = 1) (hen : dot e n = 0) (hUn : dot U n = 0) :
    let A : Matrix (Fin 4) (Fin 4) ℝ := ![Y,C,U,W]
    A.det^2 = (gramPair Y C).det * (dot U e)^2 * (dot W n)^2 := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := ![Y,C,U,W]
  let Q : Matrix (Fin 4) (Fin 4) ℝ := ![Y,C,e,n]
  have hprod (T : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) : (T*Q.transpose) i j = dot (T i) (Q j) := rfl
  have h (u w : V 4) (hu : dot u n = 0) :
      Matrix.det (![Y,C,u,w] : Matrix (Fin 4) (Fin 4) ℝ) * Q.det =
        (gramPair Y C).det * dot u e * dot w n := by
    let T : Matrix (Fin 4) (Fin 4) ℝ := ![Y,C,u,w]
    change T.det*Q.det = _
    rw [← Matrix.det_transpose Q,← Matrix.det_mul]
    have hr := det_triangular_pair (T*Q.transpose)
      (by exact hYn) (by exact hCn) (by exact hu) (by exact hYe) (by exact hCe)
    rw [hr]
    simp [hprod,T,Q,gramPair,Matrix.det_fin_two]
  have hQ : Q.det*Q.det = (gramPair Y C).det := by simpa [Q,hee,hnn] using h e n hen
  have hA : A.det*Q.det = _ := h U W hUn
  change A.det^2 = _
  apply mul_right_cancel₀ hg
  calc
      A.det^2*(gramPair Y C).det = (A.det*Q.det)^2 := by rw [← hQ]; ring
      _ = _ := by rw [hA]; ring

def leadingFrame (g : Geometry) (cell : Cell) (t θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![seedY g.seed g.c t,deriv (seedY g.seed g.c) t,modelTangent g cell (t,θ),
    deriv (fun u => modelTangent g cell (u,θ)) t]

/-- The frame volume is the wedge area of (Y,C), times R/a_c and the signed
transverse component of U_t. The ordering of the four rows is Y,C,U,U_t. -/
theorem leadingFrame_det_sq (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (cell : Cell) (t θ : ℝ) :
    let G := inCell g cell
    (leadingFrame g cell t θ).det^2 = (gramPair (seedY g.seed g.c t) (deriv (seedY g.seed g.c) t)).det *
      (radius G t/cosh (cellMidpoint cell))^2 *
      (dot (angularPerp G t θ) (deriv (fun u => modelTangent g cell (u,θ)) t))^2 := by
  let G := inCell g cell
  let a := totalPhase G t θ
  let e := frameDirection G.E t a
  let n := framePerp G.E t a
  have hshift : framePerp G.E t (a-Real.pi/2) = e := by
    simp [e,framePerp,frameDirection,sin_sub_pi_div_two,cos_sub_pi_div_two]
  have he := framePerp_pairings (E := G.E) hg.2.2.2.1 t (a-Real.pi/2)
  rw [hshift] at he
  have hD := framePerp_splitD (g := G) hg.2.2.2.1 t (a-Real.pi/2)
  rw [hshift] at hD
  have hn := angularPerp_model_pairings g hg cell (t,θ)
  have hne : dot n e = 0 := (framePerp_pairings (E := G.E) hg.2.2.2.1 t a).2.1
  have cm (x y : V 4) : dot x y = dot y x := dotProduct_comm .. 
  have hU : dot (modelTangent g cell (t,θ)) e = radius G t/cosh (cellMidpoint cell) := by
    rw [cm]
    change dot e ((cosh (cellMidpoint cell))⁻¹ • (splitD G t + velocity G t θ)) = _
    rw [velocity_eq_frameDirection]
    change e ⬝ᵥ (_ • (splitD G t + radius G t • e)) = _
    rw [dotProduct_smul,dotProduct_add,dotProduct_smul]
    change (cosh (cellMidpoint cell))⁻¹*(dot e (splitD G t)+radius G t*dot e e) = _
    rw [hD,he.1]; ring
  obtain ⟨δ,hδ,H⟩ := gramPair_curvature_uniform g.seed
  have hf := transverse_det_sq (seedY g.seed g.c t) (deriv (seedY g.seed g.c) t) (modelTangent g cell (t,θ))
    (deriv (fun u => modelTangent g cell (u,θ)) t) e n (hδ.trans_le (H g.c t)).ne'
    ((cm ..).trans he.2.2.1) ((cm ..).trans he.2.2.2.1) ((cm ..).trans hn.2.1) ((cm ..).trans hn.2.2.2)
    he.1 hn.1 ((cm ..).trans hne) ((cm ..).trans hn.2.2.1)
  rw [hU,cm _ n] at hf
  exact hf

/-- Every requested bound for the limiting determinant is attained uniformly on all cells. -/
theorem leadingFrame_margin (s : Seed) (frames : FrameChoice s) :
    ∃ c > (0:ℝ), c ≤ 1/8 ∧ ∀ M > (0:ℝ), ∃ speed : ℝ, Admissible s speed c (frames.frameAt c) ∧
      ∀ cell t, belongs cell t → ∀ θ, M ≤ |(leadingFrame ⟨s,speed,c,frames.frameAt c,cell⟩ cell t θ).det| := by
  obtain ⟨c,hc,hc',H⟩ := normal_rotation_margin s frames
  obtain ⟨δ,hδ,Hδ⟩ := gramPair_curvature_uniform s
  refine ⟨c,hc,hc',fun M hM => ?_⟩
  obtain ⟨speed,hg,HM⟩ := H (8*M/sqrt δ)
  refine ⟨speed,hg,fun cell t ht θ => ?_⟩
  let g : Geometry := ⟨s,speed,c,frames.frameAt c,cell⟩
  let e := angularPerp g t θ
  let W := deriv (fun u => modelTangent g cell (u,θ)) t
  let r := radius g t/cosh (cellMidpoint cell)
  have hper := angularPerp_model_pairings g hg cell (t,θ)
  have hm : 8*M/sqrt δ ≤ dot e W := (HM cell t ht θ).trans_eq (tangentResidual_pair hper.2.1 hper.2.2.1 W)
  have hr : 1/8 ≤ r := normalized_radius_lower g hg cell t ht
  have hsp := sqrt_pos.mpr hδ
  have hprod := mul_le_mul hr hm (by positivity) (show 0 ≤ r from (by norm_num : (0:ℝ) ≤ 1/8).trans hr)
  have hlow : M/sqrt δ ≤ r*dot e W := (show M/sqrt δ = 1/8*(8*M/sqrt δ) by ring).le.trans hprod
  have hsq := pow_le_pow_left₀ (div_nonneg hM.le hsp.le) hlow 2
  have hscale : δ*(M/sqrt δ)^2 = M^2 := by rw [div_pow,sq_sqrt hδ.le]; field_simp
  have hfinal := mul_le_mul (Hδ c t) hsq (sq_nonneg _) ((hδ.trans_le (Hδ c t)).le)
  rw [hscale,mul_pow] at hfinal
  have hid := leadingFrame_det_sq g hg cell t θ
  change (leadingFrame g cell t θ).det^2 = _ * r^2 * (dot e W)^2 at hid
  change M ≤ |(leadingFrame g cell t θ).det|
  rw [← sq_le_sq₀ hM.le (abs_nonneg _),sq_abs,hid,mul_assoc]
  exact hfinal

end HyperbolicPlane.Profiles
