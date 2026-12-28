import HyperbolicPlane.Gauss

/-! The Gauss determinant margin from the size of the four physical frame columns in §5.1. -/
noncomputable section
open scoped ContDiff Matrix
namespace HyperbolicPlane.Gauss
open Profiles

/-- Pairing a normal vector against a projected column equals pairing it against the column. -/
theorem normalPart_inner_right {F : Surface} {p : Plane} {v : Ambient}
    (hv : ∀ i, inner ℝ v (partialD i F p) = 0) (w : Ambient) :
    inner ℝ v (normalPart F p w) = inner ℝ v w := by
  simp [normalPart,inner_sub_right,inner_add_right,real_inner_smul_right,hv]

theorem normalPart_norm_le {F : Surface} {p : Plane} (hm : det (induced F) p ≠ 0) (w : Ambient) :
    ‖normalPart F p w‖ ≤ ‖w‖ := by
  let v := normalPart F p w
  have h : inner ℝ v v = inner ℝ v w := normalPart_inner_right (normalPart_orthogonal hm w) w
  have hv := real_inner_le_norm v w
  rw [← h,real_inner_self_eq_norm_sq] at hv
  change ‖v‖ ≤ ‖w‖
  by_cases hz : ‖v‖ = 0
  · rw [hz]; exact norm_nonneg _
  · exact le_of_mul_le_mul_left (by simpa only [pow_two] using hv) (lt_of_le_of_ne (norm_nonneg v) (Ne.symm hz))

/-- Contract the Cramer relation with B_tt. After Gauss this gives (5.7) in the y chart. -/
theorem reference_gauss_square {F : Surface} (hf : ContDiff ℝ ∞ F) {p : Plane}
    (hm : det (induced F) p ≠ 0) (hdet : (frameMatrix F p).det ≠ 0) :
    let A := secondForm F p 0 0
    let M := secondForm F p 0 1
    (-detQ F p)*‖A‖^2 = curvatureNumerator (induced F) p + ‖M + (relation F p 3) • A‖^2 := by
  let A := secondForm F p 0 0
  let M := secondForm F p 0 1
  let c := relation F p
  have hn := normalPart_orthogonal hm (dt (dt F) p)
  have hA (i) : inner ℝ A (partialD i F p) = 0 := hn i
  have he (i j) : inner ℝ A (secondForm F p i j) = inner ℝ A (partialD i (partialD j F) p) :=
    normalPart_inner_right hA _
  have hz := congrArg (fun v : Ambient => inner ℝ A v) (DifferentialInverse.frame_relation F p hdet)
  simp only [inner_add_right,real_inner_smul_right,inner_zero_right,hA,← he,mul_zero,zero_add] at hz
  have hK := gauss_equation F hf p hm
  have h : curvatureNumerator (induced F) p = inner ℝ A (-(c 2/1) • A-(2*c 3/1) • M)-inner ℝ M M := by
    simp only [div_one,inner_sub_right,real_inner_smul_right,neg_mul]
    change c 2*inner ℝ A A+(2*c 3)*inner ℝ A M+inner ℝ A (secondForm F p 1 1)=0 at hz
    linarith only [hz,hK]
  simpa [detQ,A,M,c] using gauss_determinant_identity A M (c 2) (c 3) 1 _ one_ne_zero h

private abbrev coords := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)
private abbrev Rows := Fin 4 → V 4

private theorem coords_bound (w : Ambient) : ‖coords w‖ ≤ ‖w‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (PiLp.norm_apply_le w)

/-- Replacing the mixed normal by M+bA in the last column preserves the frame volume. -/
private theorem corrected_frame_det (F : Surface) (p : Plane) (b : ℝ) :
    let A := secondForm F p 0 0
    let M := secondForm F p 0 1
    Matrix.det (![coords (dt F p),coords (dx F p),coords (dt (dt F) p),(2:ℝ) • coords (M+b • A)] : Rows) =
      (frameMatrix F p).det := by
  let X := dt F p
  let Y := dx F p
  let C := dt (dt F) p
  let W := dt (dx F) p
  let r (v : Ambient) := raise (induced F) p (inner ℝ v X) (inner ℝ v Y)
  let T := (frameMatrix F p).transpose
  let z : V 4 := ![-2*((r W).1+b*(r C).1),-2*((r W).2+b*(r C).2),2*b,1]
  have hu := Matrix.det_updateRow_sum T 3 z
  rw [show z 3=1 from rfl,one_smul,Matrix.det_transpose] at hu
  rw [← hu]
  congr 1
  ext i j
  fin_cases i
  · simp [Matrix.updateRow,T,frameMatrix,coords]
  · simp [Matrix.updateRow,T,frameMatrix,coords]
  · simp [Matrix.updateRow,T,frameMatrix,coords]
  · simp only [Matrix.updateRow,Function.update_self,Fin.sum_univ_four,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    change 2*((W j-((r W).1*X j+(r W).2*Y j))+b*(C j-((r C).1*X j+(r C).2*Y j))) =
      (-2*((r W).1+b*(r C).1))*X j+(-2*((r W).2+b*(r C).2))*Y j+(2*b)*C j+1*(2*W j)
    ring

/-- The required twist threshold uses bounds only for F_t, F_y and F_tt. The fourth
column is free to grow with the twist. The curvature bound 17 covers the target ratio
a²/a_c² ≤ 16 and a curvature error at most one. -/
theorem negative_det_of_frame (B : ℝ) (hB : 0 < B) :
    ∃ K > (0:ℝ), ∀ (F : Surface) (p : Plane), ContDiff ℝ ∞ F → det (induced F) p ≠ 0 →
      ‖dt F p‖ ≤ B → ‖dx F p‖ ≤ B → ‖dt (dt F) p‖ ≤ B →
      |curvatureNumerator (induced F) p| ≤ 17 → K ≤ |(frameMatrix F p).det| →
      2/B^2 < -detQ F p := by
  let R := max B 10
  have hc : Continuous (fun T : Rows => Matrix.det T) := continuous_id.matrix_det
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0:Rows) R).exists_bound_of_continuousOn hc.continuousOn
  let K := |D|+1
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K,hK,fun F p hf hm hX hY hC hcurv hframe => ?_⟩
  have hdet := abs_pos.mp (hK.trans_le hframe)
  let A := secondForm F p 0 0
  let M := secondForm F p 0 1
  let b := relation F p 3
  let v := M+b • A
  have hv : 5 < ‖v‖ := by
    by_contra! hz
    let T : Rows := ![coords (dt F p),coords (dx F p),coords (dt (dt F) p),(2:ℝ) • coords v]
    have ht : T ∈ Metric.closedBall 0 R := by
      rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (hB.le.trans (le_max_left ..))]
      intro i
      fin_cases i
      · exact ((coords_bound _).trans hX).trans (le_max_left ..)
      · exact ((coords_bound _).trans hY).trans (le_max_left ..)
      · exact ((coords_bound _).trans hC).trans (le_max_left ..)
      · change ‖(2:ℝ) • coords v‖ ≤ R
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
        exact (show 2*‖coords v‖ ≤ 10 by linarith [(coords_bound v).trans hz]).trans (le_max_right ..)
    have hbound := hD T ht
    have he : Matrix.det T = (frameMatrix F p).det := corrected_frame_det F p b
    change |Matrix.det T| ≤ D at hbound
    rw [he] at hbound
    dsimp [K] at hframe
    linarith only [hframe,hbound,le_abs_self D]
  have hnorm : ‖A‖ ≤ B := (normalPart_norm_le hm _).trans hC
  have hid : -detQ F p*‖A‖^2 = curvatureNumerator (induced F) p + ‖v‖^2 := reference_gauss_square hf hm hdet
  have hsize : 2 < -detQ F p*‖A‖^2 := by
    rw [hid]
    have h₁ := (abs_le.mp hcurv).1
    nlinarith only [h₁,pow_lt_pow_left₀ hv (by norm_num : 0 ≤ (5:ℝ)) (by decide : (2:ℕ) ≠ 0)]
  have hpos := pos_of_mul_pos_left (zero_lt_two.trans hsize) (sq_nonneg ‖A‖)
  apply (div_lt_iff₀ (sq_pos_of_pos hB)).mpr
  exact hsize.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) hpos.le)

end HyperbolicPlane.Gauss
