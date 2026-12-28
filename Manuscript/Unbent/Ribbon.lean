import HyperbolicSpace.Definitions
import Manuscript.Unbent.Angle

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! The flat ribbon before any bending. Its ruling direction at a fixed
material parameter differs from the transverse coordinate vector. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff Real
open HyperbolicSpace.Annulus HyperbolicSpace.Ribbon
namespace Manuscript.Unbent

variable {v₀ l : ℝ} {p : Plane}
  (hw : validWidth v₀) (hl : l ∈ Icc (0 : ℝ) (π / 2))

include hw hl

theorem ruling_eq (hp : |p.1| < v₀) :
    Y l (shear (angle l) p) = gamma l p.2 + p.1 • ruling l p.2 := by
  rw [Y,eta_shear hw hl hp]
  rfl

theorem ruling_velocity {v : ℝ} (hv : |v| < v₀) (t : ℝ) :
    HasDerivAt (fun s => Y l (s,angle l (s,t))) (ruling l t) v := by
  have h := (hasDerivAt_const v (gamma l t)).fun_add ((hasDerivAt_id' v).smul_const (ruling l t))
  rw [one_smul,zero_add] at h
  exact h.congr_of_eventuallyEq ((show ∀ᶠ s in 𝓝 v, |s| < v₀ from
    continuous_id'.abs.continuousAt.eventually (gt_mem_nhds hv)).mono
      fun s hs => ruling_eq hw hl (p := (s,t)) hs)

theorem central_curve (t : ℝ) : Y l (0,t) = gamma l t := by
  have he := ruling_eq hw hl (p := (0,t)) (by simpa using hw.1)
  simpa [shear,angle] using he

theorem Y_periodic {v : ℝ} (hv : |v| < v₀) : Function.Periodic (fun t => Y l (v,t)) (2 * π) := by
  intro t
  simp only [Y,eta_period hw hl hv t,gamma_periodic l _,ruling_periodic l _]

theorem Y_reflect {v : ℝ} (hv : |v| < v₀) (t : ℝ) :
    Y l (v,-t) = HyperbolicSpace.Ribbon.reflect (Y l (v,t)) := by
  simp only [Y,eta_neg hw hl hv t,gamma_neg,ruling_neg,reflect_add,reflect_smul]

theorem Y_smooth (hp : |p.1| < v₀) : ContDiffAt ℝ ∞ (Y l) p := by
  have he := eta_smooth hw hl hp
  exact (((smooth_slice (f := gamma) contDiff_gamma l).contDiffAt.comp p he).add
    (contDiffAt_fst.smul ((smooth_slice (f := ruling) contDiff_ruling l).contDiffAt.comp p he)))

theorem Y_velocity {v θ : ℝ → ℝ} {v' θ' t : ℝ}
    (hp : |v t| < v₀) (hv : HasDerivAt v v' t) (ht : HasDerivAt θ θ' t) :
    HasDerivAt (fun s => Y l (v s,θ s))
      (θ' • tangent l (eta l (v t,θ t)) + v' • binormal l (eta l (v t,θ t))) t := by
  let u := eta l (v t,θ t)
  have hd := eta_velocity hw hl hp hv ht
  have he := ((hasDerivAt_gamma l u).scomp t hd).fun_add
    (hv.fun_smul ((hasDerivAt_ruling l u).scomp t hd))
  convert he using 1
  have hn := (hw.2 l hl _ hp u).ne'
  ext i
  simp only [ruling,Pi.add_apply,Pi.smul_apply,smul_eq_mul,den,Function.comp_apply]
  dsimp only [u] at hn ⊢
  field_simp
  ring

theorem Y_θ (hp : |p.1| < v₀) : da (Y l) p = tangent l (eta l p) := by
  have hd := ((Y_smooth hw hl hp).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
  have ht := Y_velocity hw hl (v := fun _ => p.1) (θ := id) (t := p.2) hp
    (hasDerivAt_const p.2 p.1) (hasDerivAt_id' p.2)
  exact hd.unique (by simpa using ht)

theorem Y_v (hp : |p.1| < v₀) : du (Y l) p = binormal l (eta l p) := by
  have hd := ((Y_smooth hw hl hp).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
  have ht := Y_velocity hw hl (v := id) (θ := fun _ => p.2) (t := p.1) hp
    (hasDerivAt_id' p.1) (hasDerivAt_const p.1 p.2)
  exact hd.unique (by simpa using ht)

theorem Y_metric (hp : |p.1| < v₀) (v w : Plane) :
    fderiv ℝ (Y l) p v ⬝ᵥ fderiv ℝ (Y l) p w = v.1 * w.1 + v.2 * w.2 := by
  simp only [fderiv_decompose,Y_θ hw hl hp,Y_v hw hl hp,add_dotProduct,dotProduct_add,
    smul_dotProduct,dotProduct_smul,unit_speed,unit_binormal,tangent_dot_binormal,
    dotProduct_comm (binormal l _) (tangent l _),smul_eq_mul]
  ring

end Manuscript.Unbent
