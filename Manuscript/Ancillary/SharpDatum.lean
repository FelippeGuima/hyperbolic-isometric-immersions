import HyperbolicSpace.Definitions
import Manuscript.Planar.Separation

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! §5, equations (iv-scaled) and (iv-xx). Recover the variable scale
a(t) after taking the derivatives in the frozen cell coordinate. -/
noncomputable section
open Real
open scoped ContDiff
namespace HyperbolicPlane.Profiles.Planar

theorem paperModel_eq (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (c : Cell) (p : Plane) :
    let h := inCell g c
    let a := cosh p.1
    let R := radius h p.1
    let e := modelDirection h p
    let v := modelPerp h p
    paperModel g c p =
      (((seedY g.seed g.c p.1, a • deriv (seedY g.seed g.c) p.1),
       (a⁻¹ • (g.c • e₁ + R • e),
        a⁻¹ • (deriv (radius h) p.1 • e + (R * dt (phase h) p) • v))),
         (R / a * dx (phase h) p) • v) := by
  dsimp only
  have h : Admissible (inCell g c).seed (inCell g c).speed (inCell g c).c (inCell g c).E := hg
  rw [paperModel,modelDatum,modelX_eq h,dt_modelX h,dx_modelX h,smul_smul,
    show (cosh p.1)⁻¹ * (radius (inCell g c) p.1 * dx (phase (inCell g c)) p) =
      radius (inCell g c) p.1 / cosh p.1 * dx (phase (inCell g c)) p by ring]
  rfl

theorem paperDatum_limit (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (L : ℕ) (hL : 1 ≤ L) :
    let F := (constructed g.seed g.speed g.c g.E).F L
    ProfileJetLimit (fun n => paperDatum (F n) n) (paperModel g) := by
  have hr : ProfileGrowth 0 (fun c (p : Plane) => cosh p.1 / cosh (cellMidpoint c)) := by
    simpa only [div_eq_mul_inv] using cosh_growth.mul midpoint_inverse_growth
  have hs : ProfileGrowth 0 (fun c (p : Plane) => cosh (cellMidpoint c) / cosh p.1) := by
    simpa only [div_eq_mul_inv] using midpoint_growth.mul sech_growth
  let O := fun q : (ℝ × ℝ) × CramerInput => rescaleDatum q.1.1 q.1.2 q.2
  have hO : ContDiff ℝ ∞ O := by unfold O rescaleDatum; fun_prop
  have H := (((constant_limit hr).pair (constant_limit hs)).pair
    (datum_limit g hg L hL)).observe O hO
  convert H using 1
  funext c p
  simp only [Function.comp_apply,O,rescaleDatum,paperModel,modelDatum,limitData,smul_smul]
  rw [div_mul_cancel₀ _ (cosh_pos _).ne', show cosh (cellMidpoint c) / cosh p.1 *
      (cosh (cellMidpoint c))⁻¹ = (cosh p.1)⁻¹ by field_simp [(cosh_pos _).ne']]

open private toFastMap from HyperbolicPlane.FastTangents
open private partial_const_smul dx_scaledPullback from HyperbolicPlane.PhysicalScaling

private theorem physical_xx (F : Surface) {n : ℕ} (hn : 1 ≤ n) (c : Cell) (p : Plane) :
    (physicalDatum F n c p).2 =
      (cosh (cellMidpoint c) * frequency n c)⁻¹ • (dx (dx F) p).ofLp := by
  let a := cosh (cellMidpoint c)
  let k := frequency n c
  let u : Plane := (p.1,k*p.2)
  let G := fastMap F n c
  let coords := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)
  have hk : 0 < k := frequency_pos hn c
  have he : G = physicalPullback k⁻¹ F := toFastMap F n c
  have hd (f : Surface) : dx (coords ∘ f) u = coords (dx f u) := by
    change fderiv ℝ (coords ∘ f) u (0,1) = coords (fderiv ℝ f u (0,1))
    rw [coords.comp_fderiv]
    rfl
  have hp (f : Surface) : physicalPullback k⁻¹ f u = f p := by
    simp [physicalPullback,u,hk.ne']
  change partialD 1 ((k/a) • (coords ∘ dx G)) u = (a*k)⁻¹ • coords (dx (dx F) p)
  rw [partial_const_smul,Pi.smul_apply,show partialD 1 (coords ∘ dx G) u = _ from hd _,
    he,dx_physicalPullback (inv_pos.mpr hk),dx_scaledPullback (inv_pos.mpr hk),
    Pi.smul_apply,hp,map_smul,smul_smul,show k/a * (k⁻¹*k⁻¹) = (a*k)⁻¹ by field_simp]

theorem paperDatum_physical (F : Surface) {n : ℕ} (hn : 1 ≤ n) (c : Cell) (p : Plane) :
    let a := cosh p.1
    let k := frequency n c
    paperDatum F n c (p.1,k*p.2) =
      ((((dt F p).ofLp,a • (dt (dt F) p).ofLp),
      (a⁻¹ • (dx F p).ofLp,a⁻¹ • (dt (dx F) p).ofLp)),
       (a*k)⁻¹ • (dx (dx F) p).ofLp) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := physical_columns F hn c p
  have h₅ := physical_xx F hn c p
  unfold physicalDatum at h₁ h₂ h₃ h₄ h₅
  dsimp only [paperDatum,rescaleDatum]
  simp only [h₁,h₂,h₃,h₄,h₅,smul_smul]
  rw [div_mul_cancel₀ _ (cosh_pos _).ne', show cosh (cellMidpoint c) / cosh p.1 *
      (cosh (cellMidpoint c))⁻¹ = (cosh p.1)⁻¹ by field_simp [(cosh_pos _).ne'],
    show cosh (cellMidpoint c) / cosh p.1 * (cosh (cellMidpoint c) * frequency n c)⁻¹ =
      (cosh p.1 * frequency n c)⁻¹ by field_simp [(cosh_pos _).ne', (frequency_pos hn c).ne']]

end HyperbolicPlane.Profiles.Planar
