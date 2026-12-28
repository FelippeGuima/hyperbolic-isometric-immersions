import Review.CorrectionCoordinates
import HyperbolicPlane.BidiskHolomorphy

/-! Pointwise comparison of the real and complex estimates in §6. -/

noncomputable section
open scoped ContDiff
open HyperbolicPlane
namespace Manuscript.CorrectionReview

variable {G : IndependentCorrection.ComplexTensor} {w : ℝ} {g : Tensor}
    {L₀ : ℕ} {N₀ : ℕ → ℕ} {c₀ : ℝ} {F : Family}

/-- Joint complex differentiability on the open strip gives analyticity
of every entry by the two-variable Cauchy formula. -/
theorem analytic_iff :
    DifferentiableOn ℂ G (IndependentCorrection.strip w) ↔
      AnalyticOnNhd ℂ G (complexStrip w) := by
  refine ⟨fun h => ?_, fun h => h.differentiableOn⟩
  have ho : IsOpen (complexStrip w) :=
    (isOpen_lt (Complex.continuous_im.comp continuous_fst).abs continuous_const).inter
      (isOpen_lt (Complex.continuous_im.comp continuous_snd).abs continuous_const)
  have hk (k : Fin 3) (z : ℂ × ℂ) (hz : z ∈ complexStrip w) :
      DifferentiableAt ℂ (fun u => G u k) z :=
    differentiableAt_pi.mp (h.differentiableAt (ho.mem_nhds hz)) k
  have ha (k : Fin 3) : AnalyticOnNhd ℂ (fun u => G u k) (complexStrip w) := by
    apply Bidisk.analyticOnNhd_of_separately_differentiable ho
      (fun z hz => (hk k z hz).continuousAt.continuousWithinAt)
    · intro z hz
      have hd : DifferentiableAt ℂ (fun x : ℂ => (x,z.2)) z.1 := by fun_prop
      exact (hk k z hz).comp z.1 hd
    · intro z hz
      have hd : DifferentiableAt ℂ (fun y : ℂ => (z.1,y)) z.2 := by fun_prop
      exact (hk k z hz).comp z.2 hd
  exact fun z hz => analyticAt_pi_iff.mpr fun k => ha k z hz

/-- Restrict the given extension to real points before taking real parts. -/
theorem trace_smooth (hw : 0 < w) (ha : AnalyticOnNhd ℂ G (complexStrip w))
    (he : ∀ (p : Plane) k, G (p.1, p.2) k = (g p k : ℂ)) : ContDiff ℝ ∞ g := by
  let L := Complex.ofRealCLM.prodMap Complex.ofRealCLM
  refine contDiff_pi.mpr fun k => contDiff_iff_contDiffAt.mpr fun p => ?_
  have hmem : L p ∈ complexStrip w := by
    change |(p.1 : ℂ).im| < w ∧ |(p.2 : ℂ).im| < w
    simp [hw]
  have heq : (fun x => g x k) = Complex.reCLM ∘ (fun y => G y k) ∘ L :=
    funext fun x => congrArg Complex.re (he x k).symm
  rw [heq]
  exact Complex.reCLM.contDiff.contDiffAt.comp p
    (((analyticAt_pi_iff.mp (ha _ hmem) k).contDiffAt.restrict_scalars ℝ).comp p
      L.contDiff.contDiffAt)

theorem complex_bound_iff {z : ℂ × ℂ} (hz : AnalyticAt ℂ G z) (t x : ℕ) (B : ℝ) :
    ‖IndependentCorrection.dc t x G z‖ ≤ B ↔
      ∀ k, ‖mixedD t x (fun u => G u k) z‖ ≤ B := by
  rw [pi_norm_le_iff_of_nonempty]
  exact forall_congr' fun k => by
    rw [IndependentCorrection.dc, mixed_component t x hz.contDiffAt]

theorem map_derivative (t x : ℕ) {f : Surface} (hf : ContDiff ℝ ∞ f) (p : Plane) :
    IndependentCorrection.d t x f p = mixedD t x f p :=
  mixed_array t x (contDiffAt_infty.mp hf.contDiffAt _)

theorem metric_smooth {f : Surface} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (metricEntries f) := by
  have ht : ContDiff ℝ ∞ (partialD 0 f) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have hx : ContDiff ℝ ∞ (partialD 1 f) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  apply contDiff_pi.mpr
  intro k
  fin_cases k
  · exact ht.inner ℝ ht
  · exact ht.inner ℝ hx
  · exact hx.inner ℝ hx

theorem error_bound_iff {f : Surface} (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f)
    (t x : ℕ) (p : Plane) (B : ℝ) :
    ‖IndependentCorrection.d t x (g - IndependentCorrection.metric f) p‖ ≤ B ↔
      ∀ k, |mixedD t x (fun u => g u k - metricEntries f u k) p| ≤ B := by
  rw [metric_eq, pi_norm_le_iff_of_nonempty]
  refine forall_congr' fun k => ?_
  have h : ContDiffAt ℝ ∞ (g - metricEntries f) p := (hg.sub (metric_smooth hf)).contDiffAt
  rw [IndependentCorrection.d, mixed_component t x (contDiffAt_infty.mp h _), Real.norm_eq_abs]
  rfl

/-- The same L and C work with either representation of the defect. The
threshold may be raised to the one at which the maps are smooth. -/
theorem defect_iff (hg : ContDiff ℝ ∞ g) (hn : ∀ L ≥ L₀, 2 ≤ N₀ L)
    (hs : ∀ L ≥ L₀, ∀ N ≥ N₀ L, ContDiff ℝ ∞ (F L N)) :
    IndependentCorrection.defectBounds L₀ N₀ g F ↔ RealError g F L₀ := by
  constructor
  · intro h m A hA
    obtain ⟨L,hL,C,hC,n,hN,he⟩ := h m A hA
    refine ⟨L,hL,C,hC,n,(hn L hL).trans hN,?_⟩
    intro N h t x htx p
    exact (error_bound_iff hg (hs L hL N (hN.trans h)) t x p _).mp (he N h p t x htx)
  · intro h m A hA
    obtain ⟨L,hL,C,hC,n,_,he⟩ := h m A hA
    refine ⟨L,hL,C,hC,max (N₀ L) n,le_max_left ..,?_⟩
    intro N h p t x htx
    exact (error_bound_iff hg (hs L hL N ((le_max_left ..).trans h)) t x p _).mpr
      (he N ((le_max_right ..).trans h) t x htx p)

end Manuscript.CorrectionReview
