import HyperbolicPlane.PhysicalSliceOrder
import HyperbolicPlane.CramerObservation

/-! Angular independence of the two relevant tangent connection coefficients in §5.2.
They are obtained by solving the two-by-two Gram system in the physical chart. -/
noncomputable section
open Real
open scoped ContDiff Matrix
namespace HyperbolicPlane.Profiles
open private timeSlice from HyperbolicPlane.FrameConvergence

def tangentGram (Y U : V 4) := dot Y Y * dot U U - (dot Y U)^2
def tangentCoefficient (Y U X : V 4) :=
  (dot Y Y * dot U X - dot Y U * dot Y X)/tangentGram Y U

def connectionK (g : Geometry) (c : Cell) (t : ℝ) :=
  tangentCoefficient (seedY g.seed g.c t) (modelTangent g c (t,0)) (deriv (seedY g.seed g.c) t)
def connectionL (g : Geometry) (c : Cell) (t : ℝ) :=
  tangentCoefficient (seedY g.seed g.c t) (modelTangent g c (t,0)) (deriv (fun u => modelTangent g c (u,0)) t)

private theorem model_pairings (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (c : Cell) (t θ : ℝ) :
    let Y := seedY g.seed g.c t
    let U := modelTangent g c (t,θ)
    let C := deriv (seedY g.seed g.c) t
    let ac := cosh (cellMidpoint c)
    dot Y U = (g.c*(g.seed.p₀*arctan t))/ac ∧ dot U U = (cosh t/ac)^2 ∧ dot C U = g.c*(C 0)/ac := by
  let G := inCell g c
  let X := fullX G t θ
  let ac := cosh (cellMidpoint c)
  let C := deriv (seedY g.seed g.c) t
  have hl (r : ℝ) (x y : V 4) : dot (r • x) y = r*dot x y := smul_dotProduct ..
  have hr (r : ℝ) (x y : V 4) : dot x (r • y) = r*dot x y := dotProduct_smul ..
  have ha (x y : V 4) : dot C (x+y) = dot C x+dot C y := dotProduct_add ..
  have hs (x y : V 4) : dot C (x-y) = dot C x-dot C y := dotProduct_sub ..
  have hE (i : Fin 2) : dot C (G.E t i)=0 := (dotProduct_comm ..).trans (hg.2.2.2.1.2 t i i).2.2.1
  have hL (v : V 2) : dot C (liftVec G.E t v) = 0 := by simp only [liftVec,ha,hr,hE,mul_zero,zero_add]
  have hC : dot C X = g.c*C 0 := by
    simp only [X,fullX,splitD,velocity,projectedV,ha,hs,hr,hL,mul_zero,sub_zero,add_zero]
    simp [G,inCell,e₁,dot,Fin.sum_univ_four]
  have hY := seedY_dot_fullX (g := G) hg t θ
  have hU := fullX_sq (g := G) hg t θ
  change dot (seedY g.seed g.c t) (ac⁻¹ • X) = _ ∧ dot (ac⁻¹ • X) (ac⁻¹ • X) = _ ∧ dot C (ac⁻¹ • X) = _
  change dot (seedY g.seed g.c t) X = _ at hY
  change dot X X = _ at hU
  rw [hr,hl,hr,hr,hY,hC,hU]
  dsimp only [G,inCell,ac]
  simp only [div_eq_mul_inv]
  exact ⟨by ring,by ring,by ring⟩

private theorem model_gram (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (c : Cell) (t θ : ℝ) :
    tangentGram (seedY g.seed g.c t) (modelTangent g c (t,θ)) = (cosh t/cosh (cellMidpoint c))^2 := by
  have h := model_pairings g hg c t θ
  rw [tangentGram,h.1,h.2.1,seedY_self]
  field_simp [(cosh_pos t).ne',(cosh_pos (cellMidpoint c)).ne']
  <;> ring

private theorem connection_const_angle (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (c : Cell) (t θ : ℝ) :
    let Y := seedY g.seed g.c t
    let C := deriv (seedY g.seed g.c) t
    let U := modelTangent g c (t,θ)
    let W := deriv (fun u => modelTangent g c (u,θ)) t
    tangentCoefficient Y U C = connectionK g c t ∧ tangentCoefficient Y U W = connectionL g c t := by
  let Y := seedY g.seed g.c
  let U := fun z u : ℝ => modelTangent g c (u,z)
  let C := deriv Y t
  let W := fun z => deriv (U z) t
  have hY := ((seedY_smooth g.seed g.c).differentiable (by simp) t).hasDerivAt
  have hU (z : ℝ) : HasDerivAt (U z) (W z) t := (((modelTangent_growth g hg).smooth c).comp
    (contDiff_id.prodMk contDiff_const : ContDiff ℝ ∞ (fun u : ℝ => (u,z)))).differentiable (by simp) t |>.hasDerivAt
  have H (u z : ℝ) := model_pairings g hg c u z
  have hCU : dot C (U θ t) = dot C (U 0 t) := (H t θ).2.2.trans (H t 0).2.2.symm
  have hYW : dot (Y t) (W θ) = dot (Y t) (W 0) := by
    have h := dot_hasDeriv hY (hU θ)
    rw [show (fun u => dot (Y u) (U θ u)) = fun u => dot (Y u) (U 0 u) from
      funext fun u => (H u θ).1.trans (H u 0).1.symm] at h
    have he := h.unique (dot_hasDeriv hY (hU 0))
    change dot C (U θ t) + dot (Y t) (W θ) = dot C (U 0 t) + dot (Y t) (W 0) at he
    linarith
  have hUW : dot (U θ t) (W θ) = dot (U 0 t) (W 0) := by
    have h := dot_hasDeriv (hU θ) (hU θ)
    rw [show (fun u => dot (U θ u) (U θ u)) = fun u => dot (U 0 u) (U 0 u) from
      funext fun u => (H u θ).2.1.trans (H u 0).2.1.symm] at h
    have he := h.unique (dot_hasDeriv (hU 0) (hU 0))
    change dot (W θ) (U θ t) + dot (U θ t) (W θ) = dot (W 0) (U 0 t) + dot (U 0 t) (W 0) at he
    rw [show dot (W θ) (U θ t) = dot (U θ t) (W θ) from dotProduct_comm ..,
      show dot (W 0) (U 0 t) = dot (U 0 t) (W 0) from dotProduct_comm ..] at he
    linarith
  have hUC : dot (U θ t) C = dot (U 0 t) C := (dotProduct_comm ..).trans (hCU.trans (dotProduct_comm ..))
  change tangentCoefficient (Y t) (U θ t) C = tangentCoefficient (Y t) (U 0 t) C ∧
    tangentCoefficient (Y t) (U θ t) (W θ) = tangentCoefficient (Y t) (U 0 t) (W 0)
  simp only [tangentCoefficient,hUC,hUW,hYW,show dot (Y t) (U θ t) = dot (Y t) (U 0 t) from
    (H t θ).1.trans (H t 0).1.symm,show tangentGram (Y t) (U θ t) = tangentGram (Y t) (U 0 t) from
      (model_gram g hg c t θ).trans (model_gram g hg c t 0).symm,and_self]

/-- The leading angular tangent coefficient in the fast Cramer solve is the
negative combination of the two angle-independent connection coefficients. -/
theorem leading_tangential_relation (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (c : Cell) (t θ : ℝ)
    (hd : (leadingFrame g c t θ).det ≠ 0) :
    let v := leadingRelation g c t θ
    v 2 = -(connectionK g c t)*v 1-(connectionL g c t)*v 3 := by
  let Y := seedY g.seed g.c t
  let C := deriv (seedY g.seed g.c) t
  let U := modelTangent g c (t,θ)
  let W := deriv (fun u => modelTangent g c (u,θ)) t
  let v := leadingRelation g c t θ
  let Z := deriv (fun z => modelTangent g c (t,z)) θ
  let A := (leadingFrame g c t θ).transpose
  have hh : A *ᵥ v = -Z := by
    change A *ᵥ (A⁻¹ *ᵥ _) = _
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (by simpa [A] using hd)),Matrix.one_mulVec]
  have hv : A *ᵥ v = v 0 • Y + v 1 • C + v 2 • U + v 3 • W := by
    ext j; simp [A,leadingFrame,Y,C,U,W,Matrix.mulVec,dotProduct,Fin.sum_univ_four,mul_comm]
  rw [hv] at hh
  let G := inCell g c
  have hZ : Z = (radius G t/cosh (cellMidpoint c)*deriv (totalPhase G t) θ) • angularPerp G t θ := modelTangent_angle_deriv g c t θ
  obtain ⟨_,hY,hU,_⟩ := angularPerp_model_pairings g hg c (t,θ)
  have hpair (X : V 4) (hX : dot (angularPerp G t θ) X = 0) :
      v 0*dot X Y + v 1*dot X C + v 2*dot X U + v 3*dot X W = 0 := by
    have H := congrArg (dot X) hh
    have ha (r s : V 4) : dot X (r+s)=dot X r+dot X s := dotProduct_add ..
    have hs (a : ℝ) (r : V 4) : dot X (a • r)=a*dot X r := dotProduct_smul ..
    have he : dot X (angularPerp G t θ) = 0 := (dotProduct_comm ..).trans hX
    simpa only [ha,hs,hZ,show dot X (-((radius G t/cosh (cellMidpoint c)*deriv (totalPhase G t) θ) • angularPerp G t θ)) =
      -dot X ((radius G t/cosh (cellMidpoint c)*deriv (totalPhase G t) θ) • angularPerp G t θ) from dotProduct_neg ..,
      he,mul_zero,neg_zero] using H
  have h₁ := hpair Y hY
  have h₂ := hpair U hU
  rw [show dot U Y = dot Y U from dotProduct_comm ..] at h₂
  have hgram : tangentGram Y U ≠ 0 := by rw [model_gram g hg]; positivity
  obtain ⟨hκ,hLangle⟩ := connection_const_angle g hg c t θ
  change v 2 = -(connectionK g c t)*v 1-(connectionL g c t)*v 3
  rw [← hκ,← hLangle]
  change v 2 = -tangentCoefficient Y U C*v 1-tangentCoefficient Y U W*v 3
  unfold tangentCoefficient
  field_simp [hgram]
  unfold tangentGram
  linear_combination (dot Y Y)*h₂-(dot Y U)*h₁

end HyperbolicPlane.Profiles
