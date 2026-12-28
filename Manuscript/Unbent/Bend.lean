import HyperbolicSpace.Definitions
import Manuscript.Unbent.Derivatives
import Manuscript.Lemma91

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! Any smooth unit-speed plane curve bends the transverse direction isometrically.
The particular circular bend gives the representative used in Lemma 9.1. -/
noncomputable section
open Set
open scoped ContDiff Real
open HyperbolicSpace.Annulus HyperbolicSpace.Ribbon
namespace Manuscript.Unbent

variable {v₀ l : ℝ} {p : Plane} {H Z : ℝ → ℝ}
  (hw : validWidth v₀) (hl : l ∈ Icc (0 : ℝ) (π / 2))
  (hH : ContDiffAt ℝ ∞ H p.1) (hZ : ContDiffAt ℝ ∞ Z p.1)

include hw hl hH hZ

theorem bend_smooth (hp : |H p.1| < v₀) : ContDiffAt ℝ ∞ (bend l H Z) p := by
  have h₁ : ContDiffAt ℝ ∞ (fun q : Plane => Y l (H q.1,q.2)) p :=
    (Y_smooth hw hl (p := (H p.1,p.2)) hp).comp (f := fun q : Plane => (H q.1,q.2)) p
      ((hH.comp p contDiffAt_fst).prodMk contDiffAt_snd)
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact contDiffAt_pi.mp h₁ 0
  · exact contDiffAt_pi.mp h₁ 1
  · exact contDiffAt_pi.mp h₁ 2
  · exact hZ.comp p contDiffAt_fst

theorem bend_du (hp : |H p.1| < v₀) :
    du (bend l H Z) p =
    join4 (deriv H p.1 • binormal l (eta l (H p.1,p.2))) (deriv Z p.1) := by
  have hd := ((bend_smooth hw hl hH hZ hp).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
  have hv := Y_velocity hw hl hp (hH.differentiableAt (by simp)).hasDerivAt
    (hasDerivAt_const p.1 p.2)
  rw [zero_smul,zero_add] at hv
  exact hd.unique (hasDerivAt_join4 hv (hZ.differentiableAt (by simp)).hasDerivAt)

theorem bend_da (hp : |H p.1| < v₀) :
    da (bend l H Z) p = join4 (tangent l (eta l (H p.1,p.2))) 0 := by
  have hd := ((bend_smooth hw hl hH hZ hp).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
  have hv := Y_velocity hw hl (v := fun _ => H p.1) (t := p.2) hp
    (hasDerivAt_const p.2 (H p.1)) (hasDerivAt_id' p.2)
  rw [one_smul,zero_smul,add_zero] at hv
  exact hd.unique (hasDerivAt_join4 hv (hasDerivAt_const p.2 (Z p.1)))

theorem bend_metric (hp : |H p.1| < v₀)
    (hs : deriv H p.1 ^ 2 + deriv Z p.1 ^ 2 = 1) : flatMetric (bend l H Z) p := by
  intro v w
  simp only [fderiv_decompose,bend_du hw hl hH hZ hp,bend_da hw hl hH hZ hp,
    add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,join4_dot,
    unit_speed,unit_binormal,tangent_dot_binormal,
    dotProduct_comm (binormal l _) (tangent l _),smul_eq_mul]
  linear_combination v.1 * w.1 * hs

omit hH hZ in
theorem circular_bend {δ : ℝ} (hδ : 0 < δ) (hd : δ < v₀) :
    bend l (h δ) (z δ) = bent δ l := by
  have hD := jac_pos hw hδ hd hl
  funext x
  obtain ⟨q,rfl⟩ := (shearBijective hD).2 x
  rw [bent_shear hD]
  have hp := ruling_eq hw hl (p := (h δ q.1,q.2)) ((h_bound hδ q.1).trans_lt hd)
  change join4 (Y l (shear (angle l) (h δ q.1,q.2))) (z δ q.1) = _
  rw [hp]
  rfl

end Manuscript.Unbent
