import HyperbolicSpace.LinearSymmetry
import HyperbolicSpace.Scale

/-!
# Uniform stability of the two annular nondegeneracy conditions

Only the first and second derivatives enter the frame and the scalar
denominator. A compact set of such derivative data gives a single
perturbation tolerance, independent of the two scale parameters.
-/

noncomputable section
open scoped ContDiff Matrix
open Metric

namespace HyperbolicSpace.Annulus

def SurfaceControl (A C : ℝ) (J : Surface) : Prop :=
  ∀ (i : Fin 4) (l : List Bool), l.length ≤ 3 → Control A C (pd l (fun p => J p i))

def Guard (M : ℝ) (J : Surface) : Prop :=
  ∀ p, 1 ≤ M * |(frame J p).det| ∧ 1 ≤ M * |denominator J p|

variable {A B C M : ℝ} {J V : Surface}

theorem Guard.det_ne (hg : Guard M J) (p : Plane) : (frame J p).det ≠ 0 := by
  intro hz
  have h := (hg p).1
  norm_num [hz] at h

theorem Guard.denominator_ne (hg : Guard M J) (p : Plane) : denominator J p ≠ 0 := by
  intro hz
  have h := (hg p).2
  norm_num [hz] at h

theorem SurfaceControl.smooth (h : SurfaceControl A C J) : ContDiff ℝ ∞ J :=
  contDiff_pi.mpr fun i => (h i [] (by decide)).smooth

theorem SurfaceControl.frame_control (h : SurfaceControl A C J) (i j : Fin 4) :
    Control A C (fun p => frame J p i j) := by
  have hu : (fun p => du J p j) = diff false (fun p => J p j) :=
    funext fun p => du_apply h.smooth p j
  have ha : (fun p => da J p j) = diff true (fun p => J p j) :=
    funext fun p => da_apply h.smooth p j
  fin_cases i
  · change Control A C (fun p => du J p j)
    rw [hu]
    exact h j [false] (by decide)
  · change Control A C (fun p => da J p j)
    rw [ha]
    exact h j [true] (by decide)
  · have hu' : (fun p => du (du J) p j) = diff false (fun p => du J p j) :=
      funext fun p => du_apply (du_smooth h.smooth) p j
    change Control A C (fun p => du (du J) p j)
    rw [hu', hu]
    exact h j [false,false] (by decide)
  · have ha' : (fun p => da (da J) p j) = diff true (fun p => da J p j) :=
      funext fun p => da_apply (da_smooth h.smooth) p j
    change Control A C (fun p => da (da J) p j)
    rw [ha', ha]
    exact h j [true,true] (by decide)

theorem SurfaceControl.mixed_control (h : SurfaceControl A C J) (i : Fin 4) :
    Control A C (fun p => du (da J) p i) := by
  have ha : (fun p => da J p i) = diff true (fun p => J p i) :=
    funext fun p => da_apply h.smooth p i
  have hua : (fun p => du (da J) p i) = diff false (fun p => da J p i) :=
    funext fun p => du_apply (da_smooth h.smooth) p i
  rw [hua, ha]
  exact h i [true,false] (by decide)

theorem SurfaceControl.frame_bound (h : SurfaceControl A C J) (p : Plane) (i j : Fin 4) :
    |frame J p i j| ≤ C := by
  simpa [wt] using (h.frame_control i j).bound [] p

theorem SurfaceControl.mixed_bound (h : SurfaceControl A C J) (p : Plane) (i : Fin 4) :
    |du (da J) p i| ≤ C := by
  simpa [wt] using (h.mixed_control i).bound [] p

/-! The first factor stores the four rows as functions to give their
entries the sup norm, independently of any matrix norm convention. -/
private abbrev FrameJet := (Fin 4 → Vec) × Vec

private def jetAt (J : Surface) (p : Plane) : FrameJet :=
  (fun i j => frame J p i j, du (da J) p)

private def jetMatrix (z : FrameJet) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of z.1

private def jetCoeff (i : Fin 4) (z : FrameJet) : ℝ :=
  (z.2 ᵥ* (jetMatrix z)⁻¹) i

private def margins (M : ℝ) (z : FrameJet) : ℝ × ℝ :=
  (M * |(jetMatrix z).det|, M * |1 - 4 * jetCoeff 2 z * jetCoeff 3 z|)

private theorem jetAt_bound (h : SurfaceControl A C J) (p : Plane) :
    ‖jetAt J p‖ ≤ C := by
  have hC := (h 0 [] (by decide)).nonneg
  rw [Prod.norm_def, max_le_iff]
  constructor
  · apply (pi_norm_le_iff_of_nonneg hC).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg hC).mpr
    intro j
    rw [Real.norm_eq_abs]
    exact h.frame_bound p i j
  · apply (pi_norm_le_iff_of_nonneg hC).mpr
    intro j
    rw [Real.norm_eq_abs]
    exact h.mixed_bound p j

private theorem jetAt_add (hJ : ContDiff ℝ ∞ J) (hV : ContDiff ℝ ∞ V) (p : Plane) :
    jetAt (J+V) p = jetAt J p + jetAt V p := by
  have hu {F G : Surface} (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G) :
      du (F+G) = du F + du G := by
    funext x
    unfold du
    rw [fderiv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
    rfl
  have ha {F G : Surface} (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G) :
      da (F+G) = da F + da G := by
    funext x
    unfold da
    rw [fderiv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
    rfl
  simp only [jetAt, frame, hu hJ hV, ha hJ hV, hu (du_smooth hJ) (du_smooth hV),
    hu (da_smooth hJ) (da_smooth hV), ha (da_smooth hJ) (da_smooth hV)]
  apply Prod.ext
  · funext i j
    fin_cases i <;> rfl
  · rfl

private theorem jetMatrix_continuous : Continuous jetMatrix :=
  continuous_matrix fun i j =>
    (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)

private theorem jetCoeff_continuousAt (i : Fin 4) {z : FrameJet}
    (hd : (jetMatrix z).det ≠ 0) : ContinuousAt (jetCoeff i) z := by
  change ContinuousAt (fun z : FrameJet => (z.2 ᵥ* (jetMatrix z)⁻¹) i) z
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.vecMul_smul,
    Pi.smul_apply, smul_eq_mul]
  exact (jetMatrix_continuous.matrix_det.continuousAt.inv₀ hd).mul
    ((continuous_apply i).comp
      (continuous_snd.matrix_vecMul jetMatrix_continuous.matrix_adjugate)).continuousAt

private theorem margins_continuousAt (M : ℝ) {z : FrameJet}
    (hd : (jetMatrix z).det ≠ 0) : ContinuousAt (margins M) z :=
  (continuousAt_const.mul jetMatrix_continuous.matrix_det.continuousAt.abs).prodMk
    (continuousAt_const.mul (continuousAt_const.sub
      ((continuousAt_const.mul (jetCoeff_continuousAt 2 hd)).mul
        (jetCoeff_continuousAt 3 hd))).abs)

/-- Uniform continuity at the compact set allows the perturbed point
to lie outside it. Only the unperturbed determinant needs a lower bound. -/
private theorem margins_stable (M : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : FrameJet, ‖x‖ ≤ M → ‖y‖ ≤ δ →
      1 ≤ (margins M x).1 → 1 ≤ (margins M x).2 →
      1 ≤ (margins (2*M) (x+y)).1 ∧ 1 ≤ (margins (2*M) (x+y)).2 := by
  let K := closedBall (0 : FrameJet) M ∩ {z : FrameJet | 1 ≤ M * |(jetMatrix z).det|}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (continuous_const.mul jetMatrix_continuous.matrix_det.abs))
  have hc (x : FrameJet) (hx : x ∈ K) : ContinuousAt (margins M) x := by
    apply margins_continuousAt
    intro hz
    have hb : 1 ≤ M * |(jetMatrix x).det| := hx.2
    norm_num [hz] at hb
  obtain ⟨ε,hε,hsub⟩ := Metric.uniformity_basis_dist.mem_iff.mp
    (hK.uniformContinuousAt_of_continuousAt (margins M) hc
      (Metric.dist_mem_uniformity (by norm_num : (0 : ℝ) < 1/2)))
  refine ⟨ε/2, by positivity, ?_⟩
  intro x y hx hy h1 h2
  have hxK : x ∈ K := ⟨by rwa [mem_closedBall, dist_zero_right], h1⟩
  have hd : dist x (x+y) < ε := by rw [dist_self_add_right]; linarith
  have he : dist (margins M x) (margins M (x+y)) < 1/2 := hsub (a := (x,x+y)) hd hxK
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at he
  have h3 := lt_of_abs_lt he.1
  have h4 := lt_of_abs_lt he.2
  simp only [margins] at h1 h2 h3 h4 ⊢
  constructor <;> linarith

private theorem margins_jet (M : ℝ) (J : Surface) (p : Plane) :
    margins M (jetAt J p) = (M * |(frame J p).det|, M * |denominator J p|) := by
  have he : jetMatrix (jetAt J p) = frame J p := rfl
  unfold margins jetCoeff
  rw [he]
  rfl

/-- The same tolerance works at every point, for arbitrary derivative
scales A and B. The two determinant margins decrease by at most a factor two. -/
theorem guard_stable (M : ℝ) (hM : 1 ≤ M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (A B : ℝ) (J V : Surface),
      SurfaceControl A M J → Guard M J → SurfaceControl B δ V → Guard (2*M) (J+V) := by
  obtain ⟨δ,hδ,h⟩ := margins_stable M
  refine ⟨min δ M, lt_min hδ (by linarith), ?_⟩
  intro A B J V hJ hg hV p
  have hs := h (jetAt J p) (jetAt V p) (jetAt_bound hJ p)
    ((jetAt_bound hV p).trans (min_le_left _ _)) (by rw [margins_jet]; exact (hg p).1) (by rw [margins_jet]; exact (hg p).2)
  rw [← jetAt_add hJ.smooth hV.smooth, margins_jet] at hs
  exact hs

end HyperbolicSpace.Annulus
