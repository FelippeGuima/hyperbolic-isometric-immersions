import HyperbolicPlane.PhysicalMetricJets
import HyperbolicPlane.CenteredMetric
import HyperbolicPlane.CurvatureJets

/-! Curvature stability on the rescaled reference metrics from (5.5). -/
noncomputable section
open scoped ContDiff
namespace HyperbolicPlane.Profiles
open Gauss

private def slot (i j : Fin 2) : Fin 3 := ⟨i.val+j.val,by omega⟩

def referenceMetric (F : Surface) (cell : Cell) : Metric :=
  induced (physicalPullback (Real.cosh (cellMidpoint cell))⁻¹ F)

def modelMetric (s : Seed) (c : ℝ) (cell : Cell) : Metric :=
  scaledShear (shearRate s c) (Real.cosh (cellMidpoint cell))

private theorem reference_entry (F : Surface) (cell : Cell) (i j : Fin 2) (p : Plane) :
    referenceMetric F cell i j p = metricEntries (physicalPullback (Real.cosh (cellMidpoint cell))⁻¹ F) p (slot i j) := by
  fin_cases i <;> fin_cases j <;> first | rfl | exact real_inner_comm _ _

private theorem model_entry (s : Seed) (c : ℝ) (cell : Cell) (i j : Fin 2) :
    modelMetric s c cell i j = centeredTarget s c cell (slot i j) := by
  funext p
  fin_cases i <;> fin_cases j <;> simp [modelMetric,scaledShear,stationary,centeredTarget,target,slot,div_eq_mul_inv]
  all_goals ring

private theorem reference_smooth {F : Surface} (hf : ContDiff ℝ ∞ F) (cell : Cell) (i j : Fin 2) :
    ContDiff ℝ ∞ (referenceMetric F cell i j) := by
  let b := (Real.cosh (cellMidpoint cell))⁻¹
  have h : ContDiff ℝ ∞ (physicalPullback b F) := hf.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
  have hd (i : Fin 2) : ContDiff ℝ ∞ (partialD i (physicalPullback b F)) :=
    (h.fderiv_right (by simp)).clm_apply contDiff_const
  exact (hd i).inner ℝ (hd j)

private theorem model_smooth (s : Seed) (c : ℝ) (cell : Cell) (i j : Fin 2) :
    ContDiff ℝ ∞ (modelMetric s c cell i j) := by
  rw [model_entry]; exact (centeredTarget_growth s c _).smooth cell

private theorem finite_positive_bound {I : Type*} [Fintype I] (v : I → ℝ) (hv : ∀ i, 0 < v i) :
    ∃ B > (0:ℝ), ∀ i, v i ≤ B := by
  classical
  refine ⟨1+∑ i, v i,by have := Finset.sum_nonneg (s := Finset.univ) (fun i _ => (hv i).le); linarith,fun i => ?_⟩
  have h := Finset.single_le_sum (f := v) (fun j _ => (hv j).le) (Finset.mem_univ i)
  linarith

theorem model_twoJet_bound (s : Seed) (c : ℝ) :
    ∃ K > (0:ℝ), ∀ cell (p : Plane), belongs cell p.1 → ‖twoJet (modelMetric s c cell) p‖ ≤ K := by
  let idx := Fin 3 × Fin 3 × Fin 3
  have hu (v : idx) := (centeredTarget_growth s c v.1).mixed v.2.1.val v.2.2.val
  choose B hB H using hu
  obtain ⟨K,hK,h⟩ := finite_positive_bound B hB
  refine ⟨K,hK,fun cell p ht => norm_twoJet_le_of_mixed _ p (fun i j => (model_smooth s c cell i j).contDiffAt) hK.le ?_⟩
  intro i j a b
  rw [model_entry]
  let v : idx := (slot i j,a,b)
  exact (by simpa only [zpow_zero,mul_one] using H v cell p ht : ‖mixedD a.val b.val (centeredTarget s c cell (slot i j)) p‖ ≤ B v).trans (h v)

theorem reference_twoJet_error {s : Seed} {c : ℝ} {A : Approximation} {L : ℕ}
    (h : Bounds s c A L) (hL : 4 ≤ L) (hs : ∀ N ≥ 1, ContDiff ℝ ∞ (A.F L N)) :
    ∃ K > (0:ℝ), ∀ N ≥ 1, ∀ cell (p : Plane), belongs cell p.1 →
      ‖twoJet (referenceMetric (A.F L N) cell) p - twoJet (modelMetric s c cell) p‖ ≤ K/(N:ℝ)^2 := by
  let idx := Fin 3 × Fin 3
  have hu (v : idx) := physical_metric_entries_close h hL v.1.val v.2.val (by omega)
  choose B hB H using hu
  obtain ⟨K,hK,hb⟩ := finite_positive_bound B hB
  refine ⟨K,hK,fun N hN cell p ht => ?_⟩
  let m := referenceMetric (A.F L N) cell
  let g := modelMetric s c cell
  have hm (i j : Fin 2) : ContDiff ℝ ∞ (m i j) := reference_smooth (hs N hN) cell i j
  have hg (i j : Fin 2) : ContDiff ℝ ∞ (g i j) := model_smooth s c cell i j
  rw [← twoJet_sub hm hg]
  apply norm_twoJet_le_of_mixed _ p (fun i j => ((hm i j).sub (hg i j)).contDiffAt) (by positivity)
  intro i j a b
  have he : m i j - g i j = physicalMetricError s c (A.F L N) cell (slot i j) := by
    funext q; simp only [m,g,Pi.sub_apply,reference_entry,model_entry]; rfl
  change |mixedD a.val b.val (m i j - g i j) p| ≤ _
  rw [he]
  exact (H (a,b) N hN cell p (slot i j) ht).trans (div_le_div_of_nonneg_right (hb (a,b)) (sq_nonneg _))

/-- The determinant stays uniformly positive and K(m) det(m) converges uniformly
to −a²/a_c² on the physical cells, as used in the normal determinant argument. -/
theorem reference_curvature_uniform {s : Seed} {c : ℝ} {A : Approximation} {L : ℕ}
    (h : Bounds s c A L) (hL : 4 ≤ L) (hs : ∀ N ≥ 1, ContDiff ℝ ∞ (A.F L N)) {ε : ℝ} (hε : 0 < ε) :
    ∃ n ≥ 1, ∀ N ≥ n, ∀ cell (p : Plane), belongs cell p.1 →
      let m := referenceMetric (A.F L N) cell
      1/32 ≤ det m p ∧ |curvatureNumerator m p+Real.cosh p.1^2/Real.cosh (cellMidpoint cell)^2| ≤ ε := by
  obtain ⟨K,hK,hmodel⟩ := model_twoJet_bound s c
  obtain ⟨C,hC,H⟩ := reference_twoJet_error h hL hs
  have hdc : Continuous determinantJet := by unfold determinantJet; fun_prop
  obtain ⟨η,hη,hd⟩ := uniform_jet_change determinantJet hdc (K := K) (show (0:ℝ) < 1/32 by norm_num)
  obtain ⟨ξ,hξ,hcurv⟩ := uniform_jet_change (curvatureJet (1/32)) (curvatureJet_continuous (by norm_num)) (K := K) hε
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
  change |det m p - det g p| ≤ 1/32 at hd'
  have hdg := (centeredTarget_det_bounds s c cell p ht).1
  change 1/16 ≤ det g p at hdg
  have hdm : 1/32 ≤ det m p := by linarith [(abs_le.mp hd').1]
  refine ⟨hdm,?_⟩
  rw [curvatureJet_eq (fun i j => (reference_smooth (hs N hN') cell i j).contDiffAt) hdm,
      curvatureJet_eq (fun i j => (model_smooth s c cell i j).contDiffAt) (by linarith : 1/32 ≤ det g p)] at hc'
  have hsr : Differentiable ℝ (shearRate s c) := by
    exact ((Real.differentiable_arctan.const_mul s.p₀).const_mul c).div
      (Real.differentiable_cosh.pow 2) (fun t => pow_ne_zero 2 (Real.cosh_pos t).ne')
  have hh := scaledShear_curvature (shearRate s c) hsr (Real.cosh_pos (cellMidpoint cell)).ne' p
  rw [show curvatureNumerator g p = -det g p from hh,sub_neg_eq_add] at hc'
  simpa only [g,modelMetric,scaledShear_det _ (Real.cosh_pos _).ne'] using hc'

end HyperbolicPlane.Profiles
