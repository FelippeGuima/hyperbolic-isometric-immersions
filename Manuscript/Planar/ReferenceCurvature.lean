import HyperbolicPlane.ReferenceCurvature
import Manuscript.Planar.SeedWeights
import Manuscript.Planar.Strip

/-! Stability of the metric determinant and curvature in §5. Freeze the
transverse rescaling at the midpoint of a closed cell. The defect bound
through order two is already uniform after this constant rescaling. -/

noncomputable section
open scoped ContDiff
namespace HyperbolicPlane.Profiles.Planar
open Gauss
open private slot reference_entry finite_positive_bound reference_smooth from HyperbolicPlane.ReferenceCurvature

def modelMetric (s : Seed) (c : ℝ) (cell : Cell) : Metric :=
  scaledShear (shearRate s c) (Real.cosh (cellMidpoint cell))

theorem model_det_lower (s : Seed) (c : ℝ) (cell : Cell) (p : Plane)
    (ht : belongs cell p.1) : 1/16 ≤ det (modelMetric s c cell) p := by
  rw [modelMetric, scaledShear_det _ (Real.cosh_pos _).ne']
  have h := cell_cosh_comparable cell (belongs_cellMidpoint cell) ht
  apply (le_div_iff₀ (sq_pos_of_pos (Real.cosh_pos _))).mpr
  nlinarith only [pow_le_pow_left₀ (Real.cosh_pos _).le h 2]

variable {s : Seed} {c : ℝ} {A : Approximation} {L : ℕ}

def centeredTarget (s : Seed) (c : ℝ) (cell : Cell) (i : Fin 3) (p : Plane) : ℝ :=
  let ac := Real.cosh (cellMidpoint cell)
  ac⁻¹^i.val * target s c (p.1,ac⁻¹*p.2) i

/-- The first coordinate of the planar seed controls the mixed entry
of the target. Its derivatives are bounded even before rescaling. -/
theorem centeredTarget_growth (s : Seed) (hc : 0 < c) (hc1 : c < 1) (i : Fin 3) :
    ProfileGrowth 0 (fun cell => centeredTarget s c cell i) := by
  let v := fun (_ : Cell) (p : Plane) => c * IndependentApproximation.p c p.1
  have hv : ProfileGrowth 0 v := by
    have hs := (seed_time_profile s hc hc1 0).component 0
    have hp (t : ℝ) : seedY s c t 0 = IndependentApproximation.p c t := by
      change IndependentApproximation.Y c t 0 = _
      rw [IndependentApproximation.p_eq, IndependentApproximation.Y_fst]
    simp only [iteratedDeriv_zero, hp] at hs
    exact (ProfileGrowth.const c).mul hs
  let b := fun cell (p : Plane) => v cell p*(Real.cosh p.1)⁻¹
  have hb : ProfileGrowth 0 b := hv.mul (sech_growth.mono (by decide : (-1:ℤ) ≤ 0))
  let r := fun cell (p : Plane) => Real.cosh p.1*(Real.cosh (cellMidpoint cell))⁻¹
  have hr : ProfileGrowth 0 r := cosh_growth.mul midpoint_inverse_growth
  fin_cases i
  · change ProfileGrowth 0 (fun cell => centeredTarget s c cell 0)
    suffices he : (fun cell => centeredTarget s c cell 0) = fun cell (p : Plane) =>
        1 + b cell p * b cell p by
      rw [he]
      exact (ProfileGrowth.const 1).add (hb.mul hb)
    funext cell p
    simp [centeredTarget,target,shearRate,b,v]
    field_simp [(Real.cosh_pos p.1).ne']
  · change ProfileGrowth 0 (fun cell => centeredTarget s c cell 1)
    suffices he : (fun cell => centeredTarget s c cell 1) = fun cell (p : Plane) =>
        v cell p*(Real.cosh (cellMidpoint cell))⁻¹ by
      rw [he]
      exact hv.mul (midpoint_inverse_growth.mono (by decide : (-1:ℤ) ≤ 0))
    funext cell p
    simp [centeredTarget,target,shearRate,v]
    field_simp [(Real.cosh_pos p.1).ne']
  · change ProfileGrowth 0 (fun cell => centeredTarget s c cell 2)
    suffices he : (fun cell => centeredTarget s c cell 2) = fun cell (p : Plane) =>
        r cell p * r cell p by
      rw [he]
      exact hr.mul hr
    funext cell p
    simp [centeredTarget,target,r]
    ring

private theorem model_entry (s : Seed) (c : ℝ) (cell : Cell) (i j : Fin 2) :
    modelMetric s c cell i j = centeredTarget s c cell (slot i j) := by
  funext p
  fin_cases i <;> fin_cases j <;>
    simp [modelMetric,scaledShear,stationary,centeredTarget,target,slot,div_eq_mul_inv]
  all_goals ring

theorem model_smooth (s : Seed) (hc : 0 < c) (hc1 : c < 1) (cell : Cell) (i j : Fin 2) :
    ContDiff ℝ ∞ (modelMetric s c cell i j) := by
  rw [model_entry]
  exact (centeredTarget_growth s hc hc1 _).smooth cell

theorem model_twoJet_bound (s : Seed) (hc : 0 < c) (hc1 : c < 1) :
    ∃ K > (0:ℝ), ∀ cell (p : Plane), belongs cell p.1 → ‖twoJet (modelMetric s c cell) p‖ ≤ K := by
  let idx := Fin 3 × Fin 3 × Fin 3
  have hu (v : idx) := (centeredTarget_growth s hc hc1 v.1).mixed v.2.1.val v.2.2.val
  choose B hB H using hu
  obtain ⟨K,hK,h⟩ := finite_positive_bound B hB
  refine ⟨K,hK,fun cell p ht => norm_twoJet_le_of_mixed _ p
    (fun i j => (model_smooth s hc hc1 cell i j).contDiffAt) hK.le ?_⟩
  intro i j a b
  rw [model_entry]
  let v : idx := (slot i j,a,b)
  exact (by simpa only [zpow_zero,mul_one] using H v cell p ht :
    ‖mixedD a.val b.val (centeredTarget s c cell (slot i j)) p‖ ≤ B v).trans (h v)

/-- Each y derivative and each covariant y index contributes one
factor 1 / cosh(t_mid). All these factors are at most one. -/
theorem physical_metric_entries_close (hb : Bounds s c A L) (hL : 4 ≤ L)
    (j h : ℕ) (hh : h ≤ 2) :
    ∃ C > (0:ℝ), ∀ N ≥ 1, ∀ cell (p : Plane) (i k : Fin 2),
      |mixedD j h (referenceMetric (A.F L N) cell i k - modelMetric s c cell i k) p| ≤
        C / (N:ℝ)^2 := by
  obtain ⟨C,hC,H⟩ := hb.defect j h
  refine ⟨C,hC,fun N hN cell p i k => ?_⟩
  let b := (Real.cosh (cellMidpoint cell))⁻¹
  let f := fun u => metricEntries (A.F L N) u (slot i k) - target s c u (slot i k)
  have hb₀ : 0 < b := inv_pos.mpr (Real.cosh_pos _)
  have hb₁ : b ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh _)
  have he : referenceMetric (A.F L N) cell i k - modelMetric s c cell i k =
      b^(slot i k).val • physicalPullback b f := by
    funext q
    rw [Pi.sub_apply, reference_entry, model_entry, metricEntries_pullback hb₀]
    change b^(slot i k).val * _ - b^(slot i k).val * _ = b^(slot i k).val * (_ - _)
    rw [mul_sub]
  rw [he, mixedD_scaledPullback hb₀, Pi.smul_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ b^(slot i k).val * b^h)]
  have hm : b^(slot i k).val * b^h ≤ 1 :=
    mul_le_one₀ (pow_le_one₀ hb₀.le hb₁) (pow_nonneg hb₀.le _) (pow_le_one₀ hb₀.le hb₁)
  refine (mul_le_of_le_one_left (abs_nonneg _) hm).trans ?_
  apply (H N hN (p.1,b*p.2) (slot i k)).trans
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h₁ := zpow_le_zpow_right₀ hn (show (h:ℤ) - L ≤ -2 by omega)
  have h₂ := zpow_le_zpow_right₀ (Real.one_le_cosh p.1) (show 8*(h:ℤ)+2-5*L ≤ 0 by omega)
  rw [show (-2:ℤ) = -(2:ℕ) by decide,zpow_neg,zpow_natCast] at h₁
  rw [zpow_zero] at h₂
  simpa only [mul_one,div_eq_mul_inv] using mul_le_mul (mul_le_mul_of_nonneg_left h₁ hC.le) h₂
    (zpow_nonneg (Real.cosh_pos _).le _) (by positivity)

theorem reference_twoJet_error (hc : 0 < c) (hc1 : c < 1)
    (h : Bounds s c A L) (hL : 4 ≤ L) (hs : ∀ N ≥ 1, ContDiff ℝ ∞ (A.F L N)) :
    ∃ K > (0:ℝ), ∀ N ≥ 1, ∀ cell (p : Plane), belongs cell p.1 →
      ‖twoJet (referenceMetric (A.F L N) cell) p - twoJet (modelMetric s c cell) p‖ ≤ K/(N:ℝ)^2 := by
  let idx := Fin 3 × Fin 3
  have hu (v : idx) := physical_metric_entries_close h hL v.1.val v.2.val (by omega)
  choose B hB H using hu
  obtain ⟨K,hK,hb⟩ := finite_positive_bound B hB
  refine ⟨K,hK,fun N hN cell p _ => ?_⟩
  let m := referenceMetric (A.F L N) cell
  let g := modelMetric s c cell
  have hm (i j : Fin 2) : ContDiff ℝ ∞ (m i j) := reference_smooth (hs N hN) cell i j
  have hg (i j : Fin 2) : ContDiff ℝ ∞ (g i j) := model_smooth s hc hc1 cell i j
  rw [← twoJet_sub hm hg]
  apply norm_twoJet_le_of_mixed _ p (fun i j => ((hm i j).sub (hg i j)).contDiffAt) (by positivity)
  intro i j a b
  exact (H (a,b) N hN cell p i j).trans (div_le_div_of_nonneg_right (hb (a,b)) (sq_nonneg _))

/-- The same threshold gives the determinant estimate, its positive
margin, and the curvature estimate on every cell. -/
theorem reference_det_curvature_uniform
    (hc : 0 < c) (hc1 : c < 1) (h : Bounds s c A L) (hL : 4 ≤ L)
    (hs : ∀ N ≥ 1, ContDiff ℝ ∞ (A.F L N)) {ε : ℝ} (hε : 0 < ε) :
    ∃ n ≥ 1, ∀ N ≥ n, ∀ cell (p : Plane), belongs cell p.1 →
      let m := referenceMetric (A.F L N) cell
      let r := Real.cosh p.1^2 / Real.cosh (cellMidpoint cell)^2
      1/32 ≤ det m p ∧ |det m p - r| ≤ ε ∧ |curvatureNumerator m p + r| ≤ ε := by
  obtain ⟨K,_,hmodel⟩ := model_twoJet_bound s hc hc1
  obtain ⟨C,_,H⟩ := reference_twoJet_error hc hc1 h hL hs
  have hdc : Continuous determinantJet := by unfold determinantJet; fun_prop
  obtain ⟨η,hη,hd⟩ := uniform_jet_change determinantJet hdc (K := K)
    (lt_min hε (show (0:ℝ) < 1/32 by norm_num))
  obtain ⟨ξ,hξ,hcurv⟩ := uniform_jet_change (curvatureJet (1/32))
    (curvatureJet_continuous (by norm_num)) (K := K) hε
  let τ := min η ξ
  have hτ : 0 < τ := lt_min hη hξ
  obtain ⟨n,hn⟩ := exists_nat_gt (C/τ)
  refine ⟨n+1,by omega,fun N hN cell p ht => ?_⟩
  have hN' : 1 ≤ N := by omega
  have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast hN'
  have hnN : (n:ℝ) ≤ N := by exact_mod_cast (show n ≤ N by omega)
  have htol : C/(N:ℝ)^2 ≤ τ := (div_le_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le hn₁))).mpr (by
    have hle : (n:ℝ) ≤ (N:ℝ)^2 := hnN.trans (by nlinarith only [mul_le_mul_of_nonneg_left hn₁ (zero_le_one.trans hn₁)])
    linarith only [(div_lt_iff₀ hτ).mp hn,mul_le_mul_of_nonneg_left hle hτ.le])
  let m := referenceMetric (A.F L N) cell
  let g := modelMetric s c cell
  have near := (H N hN' cell p ht).trans htol
  have hd' := hd _ _ (hmodel cell p ht) (near.trans (min_le_left ..))
  have hc' := hcurv _ _ (hmodel cell p ht) (near.trans (min_le_right ..))
  change |det m p - det g p| ≤ min ε (1/32) at hd'
  have hdg : 1/16 ≤ det g p := model_det_lower s c cell p ht
  have hdm : 1/32 ≤ det m p := by linarith [(abs_le.mp (hd'.trans (min_le_right ..))).1]
  have hdet : det g p = Real.cosh p.1^2 / Real.cosh (cellMidpoint cell)^2 :=
    scaledShear_det _ (Real.cosh_pos _).ne' p
  refine ⟨hdm,?_,?_⟩
  · rw [← hdet]
    exact hd'.trans (min_le_left ..)
  · rw [curvatureJet_eq (fun i j => (reference_smooth (hs N hN') cell i j).contDiffAt) hdm,
      curvatureJet_eq (fun i j => (model_smooth s hc hc1 cell i j).contDiffAt)
        (by linarith : 1/32 ≤ det g p)] at hc'
    have hh : curvatureNumerator g p = -det g p :=
      scaledShear_curvature _ ((shearRate_smooth s hc hc1).differentiable (by simp))
        (Real.cosh_pos (cellMidpoint cell)).ne' p
    rw [hh, sub_neg_eq_add, hdet] at hc'
    exact hc'

theorem reference_curvature_uniform (hc : 0 < c) (hc1 : c < 1)
    (h : Bounds s c A L) (hL : 4 ≤ L) (hs : ∀ N ≥ 1, ContDiff ℝ ∞ (A.F L N)) {ε : ℝ} (hε : 0 < ε) :
    ∃ n ≥ 1, ∀ N ≥ n, ∀ cell (p : Plane), belongs cell p.1 →
      let m := referenceMetric (A.F L N) cell
      1/32 ≤ det m p ∧ |curvatureNumerator m p+Real.cosh p.1^2/Real.cosh (cellMidpoint cell)^2| ≤ ε := by
  obtain ⟨n,hn,H⟩ := reference_det_curvature_uniform hc hc1 h hL hs hε
  exact ⟨n,hn,fun N hN cell p ht => ⟨(H N hN cell p ht).1,(H N hN cell p ht).2.2⟩⟩

theorem reference_det_uniform (hc : 0 < c) (hc1 : c < 1)
    (h : Bounds s c A L) (hL : 4 ≤ L) (hs : ∀ N ≥ 1, ContDiff ℝ ∞ (A.F L N)) {ε : ℝ} (hε : 0 < ε) :
    ∃ n ≥ 1, ∀ N ≥ n, ∀ cell (p : Plane), belongs cell p.1 →
      |det (referenceMetric (A.F L N) cell) p - Real.cosh p.1^2 / Real.cosh (cellMidpoint cell)^2| ≤ ε := by
  obtain ⟨n,hn,H⟩ := reference_det_curvature_uniform hc hc1 h hL hs hε
  exact ⟨n,hn,fun N hN cell p ht => (H N hN cell p ht).2.1⟩

/-- K tends to -1 uniformly in the frozen coordinates. -/
theorem reference_gauss_uniform (hc : 0 < c) (hc1 : c < 1)
    (h : Bounds s c A L) (hL : 4 ≤ L) (hs : ∀ N ≥ 1, ContDiff ℝ ∞ (A.F L N)) {ε : ℝ} (hε : 0 < ε) :
    ∃ n ≥ 1, ∀ N ≥ n, ∀ cell (p : Plane), belongs cell p.1 →
      let m := referenceMetric (A.F L N) cell
      1/32 ≤ det m p ∧ |curvatureNumerator m p / det m p + 1| ≤ ε := by
  obtain ⟨n,hn,H⟩ := reference_det_curvature_uniform hc hc1 h hL hs (by positivity : 0 < ε/64)
  refine ⟨n,hn,fun N hN cell p ht => ?_⟩
  obtain ⟨hd,h₁,h₂⟩ := H N hN cell p ht
  let m := referenceMetric (A.F L N) cell
  have hpos : 0 < det m p := lt_of_lt_of_le (by norm_num) hd
  refine ⟨hd,?_⟩
  rw [div_add_one hpos.ne',abs_div,abs_of_pos hpos,div_le_iff₀ hpos]
  rw [abs_le] at h₁ h₂ ⊢
  have he := mul_le_mul_of_nonneg_left hd hε.le
  constructor <;> linarith

theorem reference_det_rescaling (F : Surface) (cell : Cell) (p : Plane) :
    let a := Real.cosh (cellMidpoint cell)
    det (referenceMetric F cell) (p.1,a*p.2) = det (induced F) p / a^2 := by
  let a := Real.cosh (cellMidpoint cell)
  have ha := Real.cosh_pos (cellMidpoint cell)
  dsimp only
  unfold det
  simp only [reference_entry, metricEntries_pullback (inv_pos.mpr ha),
    inv_mul_cancel_left₀ ha.ne', Prod.mk.eta]
  change a⁻¹^0 * induced F 0 0 p * (a⁻¹^2 * induced F 1 1 p) -
    (a⁻¹^1 * induced F 0 1 p)^2 = _
  rw [div_eq_mul_inv, ← inv_pow]
  ring

/-- In the original coordinates det(G_F) / cosh(t)^2 converges
uniformly to one on the whole plane. -/
theorem normalized_det_uniform (hc : 0 < c) (hc1 : c < 1)
    (h : Bounds s c A L) (hL : 4 ≤ L) (hs : ∀ N ≥ 1, ContDiff ℝ ∞ (A.F L N)) {ε : ℝ} (hε : 0 < ε) :
    ∃ n ≥ 1, ∀ N ≥ n, ∀ p : Plane,
      |det (induced (A.F L N)) p / Real.cosh p.1^2 - 1| ≤ ε := by
  obtain ⟨n,hn,H⟩ := reference_det_uniform hc hc1 h hL hs (by positivity : 0 < ε/16)
  refine ⟨n,hn,fun N hN p => ?_⟩
  let cell := cellAt p.1
  let a := Real.cosh (cellMidpoint cell)
  let r := Real.cosh p.1^2 / a^2
  have ha : 0 < a := Real.cosh_pos _
  have hmem : belongs cell p.1 := cellAt_spec p.1
  have hr : 1/16 ≤ r := by
    have hlow := model_det_lower s c cell p hmem
    rw [modelMetric, scaledShear_det _ ha.ne'] at hlow
    exact hlow
  have hr' : 0 < r := lt_of_lt_of_le (by norm_num) hr
  have he := H N hN cell (p.1,a*p.2) hmem
  rw [reference_det_rescaling] at he
  let D := det (induced (A.F L N)) p
  change |D / a^2 - r| ≤ ε / 16 at he
  have hid : D / Real.cosh p.1^2 - 1 = (D / a^2 - r) / r := by
    unfold r
    field_simp [(Real.cosh_pos p.1).ne']
  rw [hid, abs_div, abs_of_pos hr', div_le_iff₀ hr']
  exact he.trans (by linarith only [mul_le_mul_of_nonneg_left hr hε.le])

end HyperbolicPlane.Profiles.Planar
