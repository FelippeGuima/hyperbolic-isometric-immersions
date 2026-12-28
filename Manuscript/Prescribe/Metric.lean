import Manuscript.Prescribe.Collars
import Manuscript.Join.Correction

/-! Both diagonal velocities and the mixed term for the circular ends,
and the conversion from a coordinate Gram matrix to a bilinear identity. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff Real
open HyperbolicSpace.Annulus
namespace Manuscript.Prescribe

variable {ρ w H Z : Profile} {p : Plane} {J : Surface}

def target (ρ w : Profile) (p : Plane) : Relative.Tensor :=
  fun i j => if i = j then (if i = 0 then ρ p.1 ^ 2 else w p.1 ^ 2) else 0

theorem target_one : target one one = (fun _ => Join.unitMetric) := by
  funext p i j
  simp [target,one,Join.unitMetric]

theorem gram_of_axes (hu : du J p ⬝ᵥ du J p = ρ p.1 ^ 2)
    (ha : da J p ⬝ᵥ da J p = w p.1 ^ 2) (hm : du J p ⬝ᵥ da J p = 0) :
    Join.gram J p = target ρ w p := by
  funext i j
  fin_cases i <;> fin_cases j
  · exact hu
  · exact hm
  · exact (dotProduct_comm ..).trans hm
  · exact ha

theorem bilinear (h : Join.gram J p = target ρ w p) (x y : Plane) :
    fderiv ℝ J p x ⬝ᵥ fderiv ℝ J p y =
      ρ p.1 ^ 2 * x.1 * y.1 + w p.1 ^ 2 * x.2 * y.2 := by
  have hu : du J p ⬝ᵥ du J p = ρ p.1 ^ 2 := congrFun (congrFun h 0) 0
  have ha : da J p ⬝ᵥ da J p = w p.1 ^ 2 := congrFun (congrFun h 1) 1
  have hm : du J p ⬝ᵥ da J p = 0 := congrFun (congrFun h 0) 1
  simp only [HyperbolicSpace.Ribbon.fderiv_decompose, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul,dotProduct_comm (da J p) (du J p),
    hu, ha, hm, smul_eq_mul]
  ring

theorem injective (hρ : goodProfile ρ) (hw : goodProfile w)
    (h : Join.gram J p = target ρ w p) : Function.Injective (fderiv ℝ J p) := by
  intro x y he
  have hxy := bilinear h (x-y) (x-y)
  rw [map_sub,he,sub_self,zero_dotProduct] at hxy
  have e : (ρ p.1 * (x-y).1)^2 + (w p.1 * (x-y).2)^2 = 0 := by
    linear_combination -hxy
  obtain ⟨h₁,h₂⟩ := add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _) |>.mp e
  exact sub_eq_zero.mp <| Prod.ext
    ((mul_eq_zero.mp (sq_eq_zero_iff.mp h₁)).resolve_left (hρ.pos _).ne')
    ((mul_eq_zero.mp (sq_eq_zero_iff.mp h₂)).resolve_left (hw.pos _).ne')

private theorem circular_products (s r W dW x y h z : ℝ)
    (hs : s^2 = 1) (hxy : x^2 + y^2 = 1) :
    let U : Vec := ![s*r*dW*x, r*dW*y, s*h, z]
    let V : Vec := ![-s*W*y, W*x, 0, 0]
    U ⬝ᵥ U = (r*dW)^2 + h^2 + z^2 ∧ U ⬝ᵥ V = 0 ∧ V ⬝ᵥ V = W^2 := by
  simp [dotProduct,Fin.sum_univ_four]
  refine ⟨?_,?_,?_⟩
  · linear_combination ((r*dW*x)^2 + h^2)*hs + (r*dW)^2*hxy
  · linear_combination -(r*dW*W*x*y)*hs
  · linear_combination (W*y)^2*hs + W^2*hxy

theorem circle_derivatives {u H' Z' : ℝ} (hw : DifferentiableAt ℝ w u)
    (hH : HasDerivAt H H' u) (hZ : HasDerivAt Z Z' u) (θ : ℝ) (k : ℕ) :
    du (circle k w H Z) (u,θ) =
      ![(-1:ℝ)^k * (1/3^k) * deriv w u * Real.cos (3^k*θ),
        (1/3^k) * deriv w u * Real.sin (3^k*θ), (-1:ℝ)^k * H', Z'] ∧
    da (circle k w H Z) (u,θ) =
      ![-((-1:ℝ)^k) * w u * Real.sin (3^k*θ), w u * Real.cos (3^k*θ), 0, 0] := by
  have hd : DifferentiableAt ℝ (circle k w H Z) (u, θ) := by
    have hw' := hw.comp (u,θ) (f := Prod.fst) differentiableAt_fst
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i
    · exact ((hw'.const_mul _).mul ((differentiableAt_snd.const_mul _).cos))
    · exact ((hw'.const_mul _).mul ((differentiableAt_snd.const_mul _).sin))
    · exact (hH.differentiableAt.comp (u,θ) differentiableAt_fst).const_mul _
    · exact hZ.differentiableAt.comp (u,θ) (f := Prod.fst) differentiableAt_fst
  constructor
  · have hdu := hd.hasFDerivAt.comp_hasDerivAt u
      ((hasDerivAt_id' u).prodMk (hasDerivAt_const u θ))
    apply hdu.unique
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact (hw.hasDerivAt.const_mul ((-1:ℝ)^k * (1/3^k))).mul_const (Real.cos (3^k*θ))
    · exact (hw.hasDerivAt.const_mul ((1:ℝ)/3^k)).mul_const (Real.sin (3^k*θ))
    · exact hH.const_mul _
    · exact hZ
  · have hda := hd.hasFDerivAt.comp_hasDerivAt θ
      ((hasDerivAt_const θ u).prodMk (hasDerivAt_id' θ))
    apply hda.unique
    apply hasDerivAt_pi.mpr
    intro i
    have hx := (hasDerivAt_id' θ).const_mul ((3:ℝ)^k)
    fin_cases i
    · convert hx.cos.const_mul ((-1:ℝ)^k * (1/3^k) * w u) using 1
      simp
      field_simp
    · convert hx.sin.const_mul ((1:ℝ)/3^k * w u) using 1
      simp
      field_simp
    · exact hasDerivAt_const θ (((-1:ℝ)^k)*H u)
    · exact hasDerivAt_const θ (Z u)

theorem collar_metric (hρ : goodProfile ρ) (hw : goodProfile w) (δ a : ℝ) (k : ℕ) (p : Plane) :
    Join.gram (collar δ a k ρ w) p = target ρ w p := by
  obtain ⟨u,t⟩ := p
  obtain ⟨hu,ha⟩ := circle_derivatives (hw.1.differentiable (by simp) u)
    (height_deriv hρ.1 hw.1 δ a k u) (rise_deriv hρ.1 hw.1 δ a k u) t k
  have hs : ((-1:ℝ)^k)^2 = 1 := by rw [← pow_mul,Nat.mul_comm,pow_mul,neg_one_sq,one_pow]
  have hp := circular_products _ (1/3^k) (w u) (deriv w u)
    (Real.cos (3^k*t)) (Real.sin (3^k*t)) (horizontal δ a k ρ w u) (vertical δ a k ρ w u)
    hs (Real.cos_sq_add_sin_sq _)
  dsimp only at hp
  rw [← hu,← ha] at hp
  refine gram_of_axes ?_ hp.2.2 hp.2.1
  rw [collar,hp.1,horizontal,vertical,mul_pow (speed ..),neg_sq,mul_pow (speed ..),
    add_assoc,← mul_add,Real.sin_sq_add_cos_sq, speed_sq hρ hw]
  dsimp only
  ring

end Manuscript.Prescribe
