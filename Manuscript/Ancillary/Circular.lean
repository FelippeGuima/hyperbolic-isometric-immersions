import HyperbolicSpace.Definitions
import Manuscript.Join.Parameter
import HyperbolicSpace.Change

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! Preliminary identities used in §§10–11. The radial derivative along
a path in the family includes the parameter derivative. The end curves
are written in the same three-dimensional frame as the ribbons. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff Real
open HyperbolicSpace.Annulus HyperbolicSpace.Ribbon
namespace Manuscript.Join

theorem varying_parameter {v₀ δ u : ℝ} (hw : validWidth v₀) (hδ : 0 < δ) (hd : δ < v₀)
    (l : ℝ → ℝ) (hl : l u ∈ Icc (0:ℝ) (π/2)) (hdif : DifferentiableAt ℝ l u)
    (t : ℝ) :
    HasDerivAt (fun v => bent δ (l v) (v,t))
      (du (bent δ (l u)) (u,t) +
       deriv l u • deriv (fun k => bent δ k (u,t)) (l u)) u := by
  let f := Function.uncurry (bent δ)
  let L := fderiv ℝ f (l u,(u,t))
  have h : HasFDerivAt f L (l u,(u,t)) :=
    ((bent_smooth_at (jac_near hw hδ hd hl) (u,t)).differentiableAt (by simp)).hasFDerivAt
  have h₁ : du (bent δ (l u)) (u,t) = L (0,1,0) :=
    DFunLike.congr_fun (h.comp (u,t)
      ((hasFDerivAt_const (l u) (u,t) (𝕜 := ℝ)).prodMk (hasFDerivAt_id (u,t)))).fderiv (1,0)
  have h₂ : deriv (fun k => bent δ k (u,t)) (l u) = L (1,0) := by
    have hd₂ := (h.comp_hasDerivAt (l u) ((hasDerivAt_id' (l u)).prodMk
      (hasDerivAt_const (l u) (u,t)))).deriv
    exact hd₂
  have he : (deriv l u, (1:ℝ), (0:ℝ)) =
      ((0,1,0) : ℝ × Plane) + deriv l u • (1,0) := by simp
  rw [h₁,h₂,← map_smul,← map_add,← he]
  exact h.comp_hasDerivAt u (hdif.hasDerivAt.prodMk
    ((hasDerivAt_id' u).prodMk (hasDerivAt_const u t)))

theorem circular_data {l m : ℝ} (he : (l = 0 ∧ m = 1) ∨ (l = π/2 ∧ m = 3)) (t : ℝ) :
    torsion l t = 0 ∧ Real.sqrt (gamma l t ⬝ᵥ gamma l t) = 1/m ∧
    deriv (gamma l) t ⬝ᵥ deriv (gamma l) t = 1 ∧ gamma l t ⬝ᵥ deriv (gamma l) t = 0 := by
  rw [(hasDerivAt_gamma l t).deriv,unit_speed]
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have hb : binormal 0 = fun _ => ![0,0,1] := funext binormal_zero
    refine ⟨by simp [torsion,hb],?_,rfl,?_⟩
    · have he : gamma 0 t ⬝ᵥ gamma 0 t = 1 := by
        simp [gamma_zero,dotProduct,Fin.sum_univ_three,← sq,Real.cos_sq_add_sin_sq]
      rw [he,Real.sqrt_one,div_one]
    · simp [gamma_zero,tangent_zero,dotProduct,Fin.sum_univ_three]
      ring
  · have hb : binormal (π/2) = fun _ => ![0,0,-1] := funext binormal_pi_div_two
    refine ⟨by simp [torsion,hb],?_,rfl,?_⟩
    · have he : gamma (π/2) t ⬝ᵥ gamma (π/2) t = (1/3:ℝ)^2 := by
        simp [gamma_pi_div_two,dotProduct,Fin.sum_univ_three]
        linear_combination (1/9)*Real.cos_sq_add_sin_sq (3*t)
      rw [he,Real.sqrt_sq (by norm_num : 0 ≤ (1/3:ℝ))]
    · simp [gamma_pi_div_two,tangent_pi_div_two,dotProduct,Fin.sum_univ_three]
      ring

end Manuscript.Join

namespace Manuscript.Cyclic
open HyperbolicSpace.Blocks
open private orbit orbit_metric from HyperbolicSpace.Change

/-- The bilinear form supplied by a single passive circle of radius b. -/
theorem circle_metric {b : ℝ} (hb : 0 < b) (p v w : Plane) :
    let C := fun q : Plane => ![b*Real.exp q.1*Real.cos (q.2/b), b*Real.exp q.1*Real.sin (q.2/b)]
    fderiv ℝ C p v ⬝ᵥ fderiv ℝ C p w =
      b^2 * Real.exp (2*p.1) * v.1*w.1 + Real.exp (2*p.1) * v.2*w.2 := by
  have he : orbit b 0 = fun q : Plane => ![b*Real.exp q.1*Real.cos (q.2/b), b*Real.exp q.1*Real.sin (q.2/b)] := by
    funext q
    simp [orbit,circle,radius]
  simpa only [he,radius,pow_zero,div_one] using orbit_metric hb 0 p v w

end Manuscript.Cyclic
