import HyperbolicPlane.InitialMetricPropagation

noncomputable section
open Metric Set Complex
namespace HyperbolicPlane
open private weight_one_le from HyperbolicPlane.WeightedCauchy

/-- Real centers within two smoothing radii have uniformly comparable weights. -/
private theorem disk_weight {N b : ℕ} (hN : 1 ≤ N) {p : Plane} {w : ℂ × ℂ}
    (hw : w ∈ closedBall (realPlaneInclusion p) (2 / weight N p.1 ^ b)) (e : ℝ) :
    weight N w.1.re ^ e ≤ weight N p.1 ^ e * Real.exp (16*|e|) := by
  have hW := weight_one_le hN p.1
  have hr : 2 / weight N p.1 ^ b ≤ 2 := div_le_self (by norm_num) (one_le_pow₀ hW)
  have h := weight_rpow_le_mul_exp hN e hw
  change weight N w.1.re ^ e ≤ weight N p.1 ^ e * _ at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by linarith) _)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith : 8*(2/weight N p.1^b) ≤ 16) (abs_nonneg _))

/-- A uniform complex bound on twice the smoothing radius and a stronger
real bound imply the prescribed exponent on the full weighted domain. -/
theorem weighted_axis_propagation {N b : ℕ} (hN : 1 ≤ N) {D T : ℝ}
    (hD : 0 ≤ D) (hT : 0 ≤ T) {f : ℂ × ℂ → ℂ} {B K : ℝ}
    (hB : 0 ≤ B) (hK : 0 ≤ K)
    (ha : ∀ p : Plane, AnalyticOnNhd ℂ f (closedBall (realPlaneInclusion p) (2 / weight N p.1^b)))
    (hcoarse : ∀ (p : Plane) w, w ∈ closedBall (realPlaneInclusion p) (2 / weight N p.1^b) →
      ‖f w‖ ≤ B * weight N p.1 ^ D)
    (hreal : ∀ p : Plane, ‖f (realPlaneInclusion p)‖ ≤ K * weight N p.1 ^ (-(4*T+3*D)))
    {z : ℂ × ℂ} (hz : z ∈ weightedDomain N b 1) :
    ‖f z‖ ≤ (B+K*Real.exp (16*|-(4*T+3*D)|)) * weight N z.1.re ^ (-T) := by
  let p : Plane := (z.1.re,z.2.re)
  let v : Plane := (z.1.im,z.2.im)
  let V := realPlaneInclusion v
  let W := weight N p.1
  let C := B+K*Real.exp (16*|-(4*T+3*D)|)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hW : 1 ≤ W := weight_one_le hN _
  have hWp : 0 < W := by linarith
  let line := fun w : ℂ => realPlaneInclusion p + w • V
  have hV : ‖V‖ ≤ (W^b)⁻¹ := by
    change max ‖(z.1.im : ℂ)‖ ‖(z.2.im : ℂ)‖ ≤ _
    simp only [Complex.norm_real, Real.norm_eq_abs]
    change max |z.1.im| |z.2.im| < 1 * W ^ (-(b:ℝ)) at hz
    simpa [Real.rpow_neg hWp.le,Real.rpow_natCast] using hz.le
  have hball (w : ℂ) (hw : w ∈ closedBall 0 2) :
      line w ∈ closedBall (realPlaneInclusion p) (2/W^b) := by
    rw [mem_closedBall,dist_eq_norm]
    change ‖realPlaneInclusion p+w • V-realPlaneInclusion p‖ ≤ _
    rw [add_sub_cancel_left,norm_smul,div_eq_mul_inv]
    exact mul_le_mul (by simpa using hw) hV (norm_nonneg _) (by norm_num)
  have hline (w : ℂ) : AnalyticAt ℂ line w := by dsimp [line]; fun_prop
  have hfinal := halfDisk_weighted_bound (f := f ∘ line) (D := D) (s := T+D) hC hW
    (by positivity) (fun w hw => (ha p _ (hball w hw)).comp (hline w))
    (fun w hw => (hcoarse p _ (hball w hw)).trans (mul_le_mul_of_nonneg_right
      (show B ≤ C by dsimp [C]; linarith [mul_nonneg hK (Real.exp_pos (16*|-(4*T+3*D)|)).le]) (Real.rpow_nonneg hWp.le _)))
    (fun x hx => by
      let u : Plane := p + x • v
      have he : line (x:ℂ) = realPlaneInclusion u := by
        ext <;> simp [line,u,p,v,V,realPlaneInclusion,ContinuousLinearMap.prodMap]
      have hd := hball (x:ℂ) (by simpa [Real.norm_eq_abs] using hx)
      rw [he] at hd
      have htrans := disk_weight hN (b := b) hd (-(4*T+3*D))
      change weight N u.1 ^ _ ≤ W ^ _ * _ at htrans
      change ‖f (line (x:ℂ))‖ ≤ _
      rw [he,show D-4*(T+D) = -(4*T+3*D) by ring]
      apply (hreal u).trans ((mul_le_mul_of_nonneg_left htrans hK).trans ?_)
      dsimp only [C]
      nlinarith only [mul_nonneg hB (Real.rpow_nonneg hWp.le (-(4*T+3*D)))])
  have hi : line I = z := by
    ext <;> simp [line,p,v,V,realPlaneInclusion,ContinuousLinearMap.prodMap, mul_comm I,Complex.re_add_im]
  simpa only [Function.comp_apply,hi,show D-(T+D) = -T by ring] using hfinal

end HyperbolicPlane

