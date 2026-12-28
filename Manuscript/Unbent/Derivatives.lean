import Manuscript.Unbent.Ribbon

/-! All three second derivatives of the unbent ribbon lie along the principal normal. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff Real
open HyperbolicSpace.Annulus HyperbolicSpace.Ribbon
namespace Manuscript.Unbent

variable {v₀ l : ℝ} {p : Plane}
  (hw : validWidth v₀) (hl : l ∈ Icc (0 : ℝ) (π / 2))

include hw hl

theorem Y_θθ (hp : |p.1| < v₀) :
    da (da (Y l)) p = (curvature l (eta l p) / den l (p.1,eta l p)) • principal l (eta l p) := by
  have hd := ((da_smoothAt (Y_smooth hw hl hp)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
  have he := eta_velocity hw hl (v := fun _ => p.1) (θ := id) (t := p.2) hp
    (hasDerivAt_const p.2 p.1) (hasDerivAt_id' p.2)
  have ht := (tangent_deriv l (eta l p)).scomp p.2 he
  simp only [id_eq,Prod.mk.eta,zero_mul,sub_zero,one_div,smul_smul,← div_eq_inv_mul] at ht
  exact hd.unique (ht.congr_of_eventuallyEq (Eventually.of_forall
    (fun s => Y_θ hw hl (p := (p.1,s)) hp)))

theorem Y_vθ (hp : |p.1| < v₀) :
    du (da (Y l)) p = (-torsion l (eta l p) / den l (p.1,eta l p)) • principal l (eta l p) := by
  rw [← da_du (Y_smooth hw hl hp)]
  have hd := ((du_smoothAt (Y_smooth hw hl hp)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
  have he := eta_velocity hw hl (v := fun _ => p.1) (θ := id) (t := p.2) hp
    (hasDerivAt_const p.2 p.1) (hasDerivAt_id' p.2)
  have ht := (binormal_deriv l (eta l p)).scomp p.2 he
  simp only [id_eq,Prod.mk.eta,zero_mul,sub_zero,one_div,smul_smul,← div_eq_inv_mul] at ht
  exact hd.unique (ht.congr_of_eventuallyEq (Eventually.of_forall
    (fun s => Y_v hw hl (p := (p.1,s)) hp)))

theorem Y_vv (hp : |p.1| < v₀) :
    du (du (Y l)) p =
      (pitch l (eta l p) * torsion l (eta l p) / den l (p.1,eta l p)) • principal l (eta l p) := by
  have hd := ((du_smoothAt (Y_smooth hw hl hp)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
  have he := eta_velocity hw hl (v := id) (θ := fun _ => p.2) (t := p.1) hp
    (hasDerivAt_id' p.1) (hasDerivAt_const p.1 p.2)
  have ht := (binormal_deriv l (eta l p)).scomp p.1 he
  simp only [id_eq,Prod.mk.eta,one_mul,zero_sub,smul_smul,div_mul_eq_mul_div,neg_mul_neg] at ht
  have hn : ∀ᶠ s in 𝓝 p.1, |s| < v₀ := continuous_id'.abs.continuousAt.eventually (gt_mem_nhds hp)
  exact hd.unique (ht.congr_of_eventuallyEq (hn.mono fun s hs => Y_v hw hl (p := (s,p.2)) hs))

end Manuscript.Unbent
