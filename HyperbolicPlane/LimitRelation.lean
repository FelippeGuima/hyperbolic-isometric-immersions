import HyperbolicPlane.PhaseSensitivity
import HyperbolicPlane.LeadingDeterminant
import HyperbolicPlane.FiniteType

/-! The analytic limiting shape relation and its stationary and nonstationary angles in §5.2. -/
noncomputable section
open Real Set
open scoped ContDiff Matrix
namespace HyperbolicPlane.Profiles

open private frameDirection_time split_and_radius_smooth from HyperbolicPlane.NormalRotation

private theorem unit_analytic {f : ℝ → ℝ} {θ : ℝ} (hf : AnalyticAt ℝ f θ) (E : Frame) (t : ℝ) :
    AnalyticAt ℝ (fun z => frameDirection E t (f z)) θ ∧ AnalyticAt ℝ (fun z => framePerp E t (f z)) θ := by
  constructor <;> apply analyticAt_pi_iff.mpr <;> intro i <;> simp [frameDirection,framePerp] <;> fun_prop

theorem modelTangent_analytic (g : Geometry) (cell : Cell) (t θ : ℝ) :
    AnalyticAt ℝ (fun z => modelTangent g cell (t,z)) θ := by
  let G := inCell g cell
  have hd := (unit_analytic (totalPhase_angle_analytic G t θ) G.E t).1
  have h : AnalyticAt ℝ (fun z => (cosh (cellMidpoint cell))⁻¹ •
      (splitD G t+radius G t • frameDirection G.E t (totalPhase G t z))) θ :=
    (analyticAt_const (v := (cosh (cellMidpoint cell))⁻¹)).fun_smul ((analyticAt_const (v := splitD G t)).fun_add ((analyticAt_const (v := radius G t)).fun_smul hd))
  exact h.congr (Filter.Eventually.of_forall fun z => by
    change _ = (cosh (cellMidpoint cell))⁻¹ • (splitD G t+velocity G t z)
    rw [velocity_eq_frameDirection])

theorem modelTangent_time_analytic (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (cell : Cell) (t θ : ℝ) :
    AnalyticAt ℝ (fun z => deriv (fun u => modelTangent g cell (u,z)) t) θ := by
  let G := inCell g cell
  let ac := cosh (cellMidpoint cell)
  let φ := totalPhase G t
  let v := fun z => deriv (fun u => totalPhase G u z) t
  let P := fun z => framePerp G.E t (φ z)
  let Q := fun z => frameDirection G.E t (φ z)
  let M := fun z => ac⁻¹ • (deriv (splitD G) t + (radius G t •
    (v z • P z + cos (φ z) • deriv (fun u => G.E u 0) t + sin (φ z) • deriv (fun u => G.E u 1) t) +
      deriv (radius G) t • Q z))
  have hφ : AnalyticAt ℝ φ θ := totalPhase_angle_analytic G t θ
  obtain ⟨hQ,hP⟩ := unit_analytic hφ G.E t
  have hv := totalPhase_time_deriv_angle_analytic G hg t θ
  have hM : AnalyticAt ℝ M θ := (analyticAt_const (v := ac⁻¹)).fun_smul ((analyticAt_const (v := deriv (splitD G) t)).fun_add
    (((analyticAt_const (v := radius G t)).fun_smul (((hv.fun_smul hP).fun_add ((Real.analyticAt_cos.comp hφ).fun_smul
      (analyticAt_const (v := deriv (fun u => G.E u 0) t)))).fun_add ((Real.analyticAt_sin.comp hφ).fun_smul
      (analyticAt_const (v := deriv (fun u => G.E u 1) t))))).fun_add ((analyticAt_const (v := deriv (radius G) t)).fun_smul hQ)))
  apply hM.congr
  apply Filter.Eventually.of_forall
  intro z
  obtain ⟨hD,hR⟩ := split_and_radius_smooth G hg
  have ht := (totalPhase_time_smooth G hg z).differentiable (by simp) t
  have hd := (((hD.differentiable (by simp) t).hasDerivAt).fun_add
    (((hR.differentiable (by simp) t).hasDerivAt).fun_smul (frameDirection_time (E := G.E) hg.2.2.2.1 ht.hasDerivAt))).const_smul ac⁻¹
  have he (u : ℝ) : modelTangent g cell (u,z) = ac⁻¹ •
      (splitD G u + radius G u • frameDirection G.E u (totalPhase G u z)) := by
    change ac⁻¹ • (splitD G u + velocity G u z) = _; rw [velocity_eq_frameDirection]
  change M z = deriv (fun u => modelTangent g cell (u,z)) t
  rw [funext he]
  exact hd.deriv.symm

/-- Coordinates of -U_θ in the limiting frame with rows Y,C,U,U_t.
The coefficient of C is u₀ and that of U_t is 2b₀. -/
def leadingRelation (g : Geometry) (cell : Cell) (t θ : ℝ) : V 4 :=
  (leadingFrame g cell t θ).transpose⁻¹ *ᵥ -deriv (fun z => modelTangent g cell (t,z)) θ

private theorem analyticDet {A : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {θ : ℝ}
    (h : ∀ i j, ContDiffAt ℝ ω (fun z => A z i j) θ) : ContDiffAt ℝ ω (fun z => (A z).det) θ := by
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => h (σ i) i)

private theorem analyticInv {A : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {θ : ℝ}
    (h : ∀ i j, ContDiffAt ℝ ω (fun z => A z i j) θ) (hd : (A θ).det ≠ 0) (i j : Fin 4) :
    ContDiffAt ℝ ω (fun z => (A z)⁻¹ i j) θ := by
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,Matrix.adjugate_apply]
  apply ((analyticDet h).inv hd).mul
  apply analyticDet
  intro k m
  by_cases hkj : k = j
  · subst k; simp only [Matrix.updateRow_self]; exact contDiffAt_const
  · simpa [Matrix.updateRow_ne hkj] using h k m

theorem leadingRelation_analytic (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (cell : Cell) (t θ : ℝ)
    (hd : (leadingFrame g cell t θ).det ≠ 0) (i : Fin 4) :
    AnalyticAt ℝ (fun z => leadingRelation g cell t z i) θ := by
  let A := fun z => (leadingFrame g cell t z).transpose
  have h (a b : Fin 4) : ContDiffAt ℝ ω (fun z => A z a b) θ := by
    fin_cases b
    · exact contDiffAt_const
    · exact contDiffAt_const
    · exact ((analyticAt_pi_iff.mp (modelTangent_analytic g cell t θ)) a).contDiffAt
    · exact ((analyticAt_pi_iff.mp (modelTangent_time_analytic g hg cell t θ)) a).contDiffAt
  have hi : (A θ).det ≠ 0 := by simpa [A] using hd
  have hθ := (modelTangent_analytic g cell t θ).deriv
  apply ContDiffAt.analyticAt
  exact ContDiffAt.sum (s := Finset.univ) fun j _ => (analyticInv h hi i j).mul
    (((analyticAt_pi_iff.mp hθ) j).neg.contDiffAt)

theorem leadingRelation_transverse (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (cell : Cell) (t θ : ℝ)
    (hd : (leadingFrame g cell t θ).det ≠ 0) :
    let G := inCell g cell
    let e := angularPerp G t θ
    let W := deriv (fun u => modelTangent g cell (u,θ)) t
    leadingRelation g cell t θ 3 * dot e W =
      -(radius G t/cosh (cellMidpoint cell)*deriv (totalPhase G t) θ) := by
  let A := (leadingFrame g cell t θ).transpose
  let v := leadingRelation g cell t θ
  let G := inCell g cell
  let e := angularPerp G t θ
  let Z := deriv (fun z => modelTangent g cell (t,z)) θ
  have hi : IsUnit A.det := by simpa [A] using isUnit_iff_ne_zero.mpr hd
  have hz : A *ᵥ v = -Z := by
    change A *ᵥ (A⁻¹ *ᵥ -Z) = _
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hi,Matrix.one_mulVec]
  have hvec : A *ᵥ v = v 0 • seedY g.seed g.c t + v 1 • deriv (seedY g.seed g.c) t +
      v 2 • modelTangent g cell (t,θ) + v 3 • deriv (fun u => modelTangent g cell (u,θ)) t := by
    ext i
    simp [A,leadingFrame,Matrix.mulVec,dotProduct,Fin.sum_univ_four,mul_comm]
  rw [hvec] at hz
  have H := angularPerp_model_pairings g hg cell (t,θ)
  have hpair := congrArg (fun w => dot e w) hz
  have ha (x y : V 4) : dot e (x+y) = dot e x+dot e y := dotProduct_add ..
  have hm (x : V 4) (r : ℝ) : dot e (r • x) = r*dot e x := dotProduct_smul ..
  have hZ : Z = (radius G t/cosh (cellMidpoint cell)*deriv (totalPhase G t) θ) • e := modelTangent_angle_deriv g cell t θ
  have hn : dot e (-Z) = - dot e Z := dotProduct_neg ..
  dsimp only at hpair
  rw [ha,ha,ha,hm,hm,hm,hm,hn,hZ,hm] at hpair
  have hY : dot e (seedY g.seed g.c t) = 0 := H.2.1
  have hC : dot e (deriv (seedY g.seed g.c) t) = 0 := H.2.2.2
  have hU : dot e (modelTangent g cell (t,θ)) = 0 := H.2.2.1
  have he : dot e e = 1 := H.1
  simpa only [hY,hC,hU,he,mul_zero,zero_add,mul_one] using hpair

end HyperbolicPlane.Profiles
