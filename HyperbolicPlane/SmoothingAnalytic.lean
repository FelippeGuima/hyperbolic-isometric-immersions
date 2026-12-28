import HyperbolicPlane.KernelBounds
import HyperbolicPlane.AnalyticIntegral
import HyperbolicPlane.ComplexContinuation

/-! Joint holomorphy and polynomial reproduction of the variable-scale Gaussian
of (6.5) on a strip of width independent of the real center and frequency. -/
noncomputable section
open MeasureTheory Metric Complex Set
namespace HyperbolicPlane.Gaussian

private def kernelExtension (N b : ℕ) (H : Bivariate) (w : (ℂ × ℂ) × (ℂ × ℂ)) : ℂ :=
  let a := inverseKernelScale N b w.2.1
  let x := a*(w.2.1-w.1.1)
  let y := a*(w.2.2-w.1.2)
  a^2*(JetStability.ceval H ![x,y]*Complex.exp (-(x^2+y^2)))

private theorem extension_entire (N b : ℕ) (H : Bivariate) (w : (ℂ × ℂ) × (ℂ × ℂ)) :
    AnalyticAt ℂ (kernelExtension N b H) w := by
  let a := fun p : (ℂ × ℂ) × (ℂ × ℂ) => inverseKernelScale N b p.2.1
  have ha : AnalyticAt ℂ a w :=
    (analyticAt_const.mul ((analyticAt_const.add (Complex.analyticAt_cosh.comp
      (analyticAt_fst.comp analyticAt_snd))).pow 8)).pow b
  let x := fun p : (ℂ × ℂ) × (ℂ × ℂ) => a p*(p.2.1-p.1.1)
  let y := fun p : (ℂ × ℂ) × (ℂ × ℂ) => a p*(p.2.2-p.1.2)
  have hx : AnalyticAt ℂ x w := ha.mul ((analyticAt_fst.comp analyticAt_snd).sub (analyticAt_fst.comp analyticAt_fst))
  have hy : AnalyticAt ℂ y w := ha.mul ((analyticAt_snd.comp analyticAt_snd).sub (analyticAt_snd.comp analyticAt_fst))
  have he : AnalyticAt ℂ (fun p => JetStability.ceval H ![x p,y p]) w := by
    apply AnalyticAt.aeval_mvPolynomial (f := fun p => ![x p,y p])
    intro i; fin_cases i <;> first | exact hx | exact hy
  exact (ha.pow 2).mul (he.mul ((hx.pow 2).add (hy.pow 2)).neg.cexp')

private theorem kernel_continuous (N b : ℕ) (H : Bivariate) :
    Continuous (fun p : Plane × (ℂ × ℂ) => smoothingKernel N b H p.2 p.1) := by
  have h : Continuous (kernelExtension N b H) := continuous_iff_continuousAt.mpr
    (fun w => (extension_entire N b H w).continuousAt)
  change Continuous ((kernelExtension N b H) ∘ (fun p : Plane × (ℂ × ℂ) => (realPlaneInclusion p.1,p.2)))
  exact h.comp ((realPlaneInclusion.continuous.comp continuous_fst).prodMk continuous_snd)

private theorem kernel_entire (N b : ℕ) (H : Bivariate) (u : Plane) (z : ℂ × ℂ) :
    AnalyticAt ℂ (fun w => smoothingKernel N b H w u) z :=
  (extension_entire N b H (realPlaneInclusion u,z)).comp (analyticAt_const.prod analyticAt_id)

private theorem bound_at_center {F : Plane → ℝ} {D k : ℝ} (hk : 0 ≤ k)
    (hg : ∀ u, ‖F u‖ ≤ D*Real.exp (k*‖u‖)) (hD : 0 ≤ D)
    (p u : Plane) {A : ℝ} (hA : 0 < A) :
    ‖F u‖ ≤ D*Real.exp (k*‖p‖)*Real.exp (k/A*‖A • (p-u)‖) := by
  rw [mul_assoc,← Real.exp_add,norm_smul,show ‖A‖ = A by rw [Real.norm_eq_abs,abs_of_pos hA]]
  apply (hg _).trans
  apply mul_le_mul_of_nonneg_left _ hD
  rw [Real.exp_le_exp, show k/A*(A*‖p-u‖) = k*‖p-u‖ by field_simp]
  have h := norm_add_le (u-p) p
  rw [sub_add_cancel,norm_sub_rev] at h
  linarith [mul_le_mul_of_nonneg_left h hk]

/-- On a fixed strip the kernel times any continuous input of at most exponential
growth is integrable, and its integral is jointly analytic. The strip works
for every positive frequency and every such input. -/
theorem gaussianSmoothing_analytic (b : ℕ) (H : Bivariate) :
    ∃ ρ > (0:ℝ), ∀ N : ℕ, 0 < N → ∀ F : Plane → ℝ, Continuous F →
      (∃ D ≥ (0:ℝ), ∃ k ≥ (0:ℝ), ∀ u, ‖F u‖ ≤ D*Real.exp (k*‖u‖)) →
      let U := {z : ℂ × ℂ | |z.1.im| < ρ}
      AnalyticOnNhd ℂ (gaussianSmoothing N b H F) U ∧
      ∀ z ∈ U, Integrable (fun u => smoothingKernel N b H z u * F u) := by
  obtain ⟨ρ,hρ,Hρ⟩ := smoothingKernel_bound b H
  refine ⟨ρ,hρ,fun N hN F hF ⟨D,hD,k,hk,hg⟩ => ?_⟩
  let f := fun (u : Plane) (z : ℂ × ℂ) => smoothingKernel N b H z u * (F u : ℂ)
  have hc : Continuous f.uncurry := (kernel_continuous N b H).mul (Complex.continuous_ofReal.comp (hF.comp continuous_fst))
  have ha (u z) : AnalyticAt ℂ (f u) z := (kernel_entire N b H u z).mul analyticAt_const
  let U := {z : ℂ × ℂ | |z.1.im| < ρ}
  have hb (w : ℂ × ℂ) (hw : w ∈ U) : ∃ r > (0:ℝ), ∃ B : Plane → ℝ, Integrable B ∧
      ∀ u z, z ∈ closedBall w (2*r) → ‖f u z‖ ≤ B u := by
    let p : Plane := (w.1.re,w.2.re)
    let A := weight N p.1 ^ b
    have hA : 0 < A := by dsimp [A,weight]; positivity
    let r := (ρ - |w.1.im|)/4
    have hr : 0 < r := by dsimp [r]; exact div_pos (sub_pos.mpr hw) (by norm_num)
    let K := A*(2*r + max |w.1.im| |w.2.im|)
    have hK : 0 ≤ K := mul_nonneg hA.le (add_nonneg (by positivity) ((abs_nonneg _).trans (le_max_left ..)))
    obtain ⟨C,hC,n,HB⟩ := Hρ K hK
    let M := (C*A^2)*(D*Real.exp (k*‖p‖))
    refine ⟨r,hr,fun u => M*tailWeight n (k/A) (A • (p-u)),?_,?_⟩
    · exact (((tailWeight_integrable n (k/A)).comp_smul hA.ne').comp_sub_left p).const_mul M
    · intro u z hz
      have coord (v w : ℂ) (h : dist v w ≤ 2*r) : ‖v-(w.re:ℂ)‖ ≤ 2*r+|w.im| := by
        have he : dist w (w.re:ℂ) = |w.im| := by rw [Complex.dist_of_re_eq (z := w) (w := (w.re:ℂ)) rfl]; simp [Real.dist_eq]
        calc
          _ ≤ dist v w + dist w (w.re:ℂ) := dist_triangle _ _ _
          _ ≤ _ := by linarith
      have zz := max_le_iff.mp (mem_closedBall.mp hz : max (dist z.1 w.1) (dist z.2 w.2) ≤ 2*r)
      have h₁ := coord _ _ zz.1
      have h₂ := coord _ _ zz.2
      have hsmall : ‖z.1-(p.1:ℂ)‖ < ρ := by
        change |w.1.im| < ρ at hw
        dsimp [r] at h₁
        dsimp [p]; linarith
      have hbound := HB N hN p u z hsmall
        (mul_le_mul_of_nonneg_left (h₁.trans (add_le_add_left (le_max_left ..) _)) hA.le)
        (mul_le_mul_of_nonneg_left (h₂.trans (add_le_add_left (le_max_right ..) _)) hA.le)
      have hh := bound_at_center hk hg hD p u hA
      change ‖smoothingKernel N b H z u * (F u : ℂ)‖ ≤ _
      rw [norm_mul,Complex.norm_real]
      apply (mul_le_mul hbound hh (norm_nonneg _) (by dsimp [tailWeight]; positivity)).trans_eq
      simp [M,A,tailWeight]
      ring
  refine ⟨integral_analytic_of_local_bound hc ha (isOpen_lt (by fun_prop) continuous_const) hb,?_⟩
  intro z hz
  obtain ⟨r,hr,B,hB,HB⟩ := hb z hz
  exact hB.mono' (hc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun u => HB u z (mem_closedBall_self (by positivity))))

end HyperbolicPlane.Gaussian
