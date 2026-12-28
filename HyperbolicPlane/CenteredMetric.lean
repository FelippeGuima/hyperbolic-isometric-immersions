import HyperbolicPlane.ScaledMetricError
import HyperbolicPlane.ShearCurvature

/-! The determinant and uniform jets of the centered target tensor on the frequency cells. -/
noncomputable section
namespace HyperbolicPlane.Profiles

theorem midpoint_inverse_growth :
    ProfileGrowth (-1) (fun cell (_ : Plane) => (Real.cosh (cellMidpoint cell))⁻¹) := by
  refine ⟨fun _ => contDiff_const,fun w => ?_⟩
  cases w with
  | nil =>
    refine ⟨4,by norm_num,fun cell p ht => ?_⟩
    have h := cell_cosh_comparable cell ht (belongs_cellMidpoint cell)
    change |(Real.cosh (cellMidpoint cell))⁻¹| ≤ _
    rw [abs_of_pos (inv_pos.mpr (Real.cosh_pos _)),zpow_neg_one,← div_eq_mul_inv]
    apply (le_div_iff₀ (Real.cosh_pos _)).mpr
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀ (Real.cosh_pos _)).mpr h
  | cons i w =>
    obtain ⟨C,hC,h⟩ := (ProfileGrowth.zero (E := ℝ) (-1)).jets w
    refine ⟨C,hC,fun cell p ht => ?_⟩
    rw [orderedJet,show partialD i (fun _ : Plane => (Real.cosh (cellMidpoint cell))⁻¹) = 0 by funext z; simp [partialD]]
    exact h cell p ht

def centeredTarget (s : Seed) (c : ℝ) (cell : Cell) (i : Fin 3) (p : Plane) : ℝ :=
  let ac := Real.cosh (cellMidpoint cell)
  ac⁻¹^i.val * target s c (p.1,ac⁻¹*p.2) i

theorem centeredTarget_growth (s : Seed) (c : ℝ) (i : Fin 3) :
    ProfileGrowth 0 (fun cell => centeredTarget s c cell i) := by
  let v := fun (_ : Cell) (p : Plane) => c*(s.p₀*Real.arctan p.1)
  have hv : ProfileGrowth 0 v := by
    have hs := (seed_time_profile s c 0).component 0
    simp only [iteratedDeriv_zero] at hs
    exact (ProfileGrowth.const c).mul hs
  let b := fun cell (p : Plane) => v cell p*(Real.cosh p.1)⁻¹
  have hb : ProfileGrowth 0 b := hv.mul (sech_growth.mono (by decide : (-1:ℤ) ≤ 0))
  let r := fun cell (p : Plane) => Real.cosh p.1*(Real.cosh (cellMidpoint cell))⁻¹
  have hr : ProfileGrowth 0 r := cosh_growth.mul midpoint_inverse_growth
  fin_cases i
  · change ProfileGrowth 0 (fun cell => centeredTarget s c cell 0)
    suffices he : (fun cell => centeredTarget s c cell 0) = fun cell (p : Plane) => 1 + b cell p * b cell p by
      rw [he]; exact (ProfileGrowth.const 1).add (hb.mul hb)
    funext cell p
    simp [centeredTarget,target,shearRate,b,v]
    field_simp [(Real.cosh_pos p.1).ne'] <;> ring
  · change ProfileGrowth 0 (fun cell => centeredTarget s c cell 1)
    suffices he : (fun cell => centeredTarget s c cell 1) = fun cell (p : Plane) => v cell p*(Real.cosh (cellMidpoint cell))⁻¹ by
      rw [he]; exact hv.mul (midpoint_inverse_growth.mono (by decide : (-1:ℤ) ≤ 0))
    funext cell p
    simp [centeredTarget,target,shearRate,v]
    field_simp [(Real.cosh_pos p.1).ne'] <;> ring
  · change ProfileGrowth 0 (fun cell => centeredTarget s c cell 2)
    suffices he : (fun cell => centeredTarget s c cell 2) = fun cell (p : Plane) => r cell p * r cell p by
      rw [he]; exact hr.mul hr
    funext cell p
    simp [centeredTarget,target,r]; ring

theorem centeredTarget_det_bounds (s : Seed) (c : ℝ) (cell : Cell) (p : Plane) (ht : belongs cell p.1) :
    let m := Gauss.scaledShear (shearRate s c) (Real.cosh (cellMidpoint cell))
    1/16 ≤ Gauss.det m p ∧ Gauss.det m p ≤ 16 := by
  dsimp only
  rw [Gauss.scaledShear_det _ (Real.cosh_pos _).ne']
  let a := Real.cosh p.1
  let ac := Real.cosh (cellMidpoint cell)
  have ha : 0 < a := Real.cosh_pos _
  have hc : 0 < ac := Real.cosh_pos _
  have h₁ : a ≤ 4*ac := cell_cosh_comparable cell ht (belongs_cellMidpoint cell)
  have h₂ : ac ≤ 4*a := cell_cosh_comparable cell (belongs_cellMidpoint cell) ht
  constructor
  · exact (le_div_iff₀ (sq_pos_of_pos hc)).mpr (by nlinarith only [pow_le_pow_left₀ hc.le h₂ 2])
  · exact (div_le_iff₀ (sq_pos_of_pos hc)).mpr (by nlinarith only [pow_le_pow_left₀ ha.le h₁ 2])

end HyperbolicPlane.Profiles
