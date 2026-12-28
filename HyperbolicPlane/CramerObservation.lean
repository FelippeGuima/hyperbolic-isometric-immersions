import HyperbolicSpace.Definitions
import HyperbolicPlane.UniformProfileJets
import HyperbolicPlane.NormalizedRelation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! A smooth Cramer solve agreeing with the true inverse on a fixed determinant
margin, used solely to take uniform limits of all coefficient derivatives. -/
noncomputable section
open Real
open scoped ContDiff Matrix Topology
namespace HyperbolicPlane.Profiles

def protectedRecip (δ x : ℝ) := x/(x^2 + (1-Real.smoothTransition (x^2/δ^2)))

private theorem protectedRecip_smooth (δ : ℝ) : ContDiff ℝ ∞ (protectedRecip δ) := by
  have hn (x : ℝ) : x^2 + (1-Real.smoothTransition (x^2/δ^2)) ≠ 0 := by
    by_cases hx : x=0
    · simp [hx]
    · have hh := Real.smoothTransition.le_one (x := x^2/δ^2)
      nlinarith [sq_pos_of_ne_zero hx]
  exact contDiff_id.div ((contDiff_id.pow 2).add (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_id.pow 2).div_const _)))) hn

private theorem protectedRecip_eq {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ |x|) : protectedRecip δ x = x⁻¹ := by
  have hs := pow_le_pow_left₀ hδ.le hx 2
  rw [sq_abs] at hs
  rw [protectedRecip,Real.smoothTransition.one_of_one_le ((one_le_div (sq_pos_of_pos hδ)).mpr hs)]
  field_simp [(abs_pos.mp (hδ.trans_le hx))]
  <;> ring

def observedCramer (δ : ℝ) (q : CramerInput) : V 4 :=
  (protectedRecip δ (observationFrame q).det • (observationFrame q).adjugate) *ᵥ (-q.2)

theorem observedCramer_eq {δ : ℝ} (hδ : 0 < δ) (q : CramerInput) (hq : δ ≤ |(observationFrame q).det|) :
    observedCramer δ q = (observationFrame q)⁻¹ *ᵥ (-q.2) := by
  simp only [observedCramer,protectedRecip_eq hδ hq,Matrix.inv_def,Ring.inverse_eq_inv]

theorem observedCramer_smooth (δ : ℝ) : ContDiff ℝ ∞ (observedCramer δ) := by
  have hF (i j : Fin 4) : ContDiff ℝ ∞ (fun q => observationFrame q i j) := by
    fin_cases j <;> unfold observationFrame <;> simp [Matrix.transpose_apply] <;> fun_prop
  have det_reg (M : CramerInput → Matrix (Fin 4) (Fin 4) ℝ) (hm : ∀ i j, ContDiff ℝ ∞ (fun q => M q i j)) :
      ContDiff ℝ ∞ (fun q => (M q).det) := by
    simp only [Matrix.det_apply']
    exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hm (σ i) i)
  have hd := (protectedRecip_smooth δ).comp (det_reg _ hF)
  have ha (i j : Fin 4) : ContDiff ℝ ∞ (fun q => (observationFrame q).adjugate i j) := by
    simp only [Matrix.adjugate_apply]
    apply det_reg
    intro k m
    by_cases hk : k=j
    · subst k; simp only [Matrix.updateRow_self]; exact contDiff_const
    · simpa [Matrix.updateRow_ne hk] using hF k m
  apply contDiff_pi.mpr
  intro i
  change ContDiff ℝ ∞ (fun q : CramerInput => ∑ j, (protectedRecip δ (observationFrame q).det * (observationFrame q).adjugate i j) * (-q.2 j))
  apply ContDiff.sum (s := Finset.univ)
  intro j _
  exact (hd.mul (ha i j)).mul ((contDiff_pi.mp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : CramerInput → V 4)) j).neg)

end HyperbolicPlane.Profiles
