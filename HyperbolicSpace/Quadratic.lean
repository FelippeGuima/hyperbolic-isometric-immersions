import HyperbolicSpace.Algebra
import HyperbolicSpace.Stability

/-! Quadratic error in the metric and its smooth scale estimate. -/

noncomputable section
open scoped ContDiff Matrix

namespace HyperbolicSpace.Annulus

/-- The three independent coefficients of the first fundamental form, in
the same order as the coefficients of the linear variation. -/
def metric (J : Surface) : Tensor :=
  ![fun p => du J p ⬝ᵥ du J p,
    fun p => du J p ⬝ᵥ da J p,
    fun p => da J p ⬝ᵥ da J p]

def TensorControl (A C : ℝ) (h : Tensor) : Prop := ∀ i, Control A C (h i)

variable {A C : ℝ} {J V : Surface} {h : Tensor}

/-- The part of the induced metric beyond its first variation is exactly
the metric of the perturbation. -/
theorem metric_add (hJ : ContDiff ℝ ∞ J) (hV : ContDiff ℝ ∞ V) :
    metric (J + V) = metric J + metricVariation J V + metric V := by
  funext i p
  have hd := fderiv_add (hJ.differentiable (by simp) p) (hV.differentiable (by simp) p)
  have hu : du (J + V) p = du J p + du V p := by rw [du, hd]; rfl
  have ha : da (J + V) p = da J p + da V p := by rw [da, hd]; rfl
  fin_cases i <;> simp [metric, metricVariation, hu, ha, add_dotProduct,
    dotProduct_add, dotProduct_comm] <;> ring

theorem metricVariation_smul (_hJ : ContDiff ℝ ∞ J) (hV : ContDiff ℝ ∞ V) (x : ℝ) :
    metricVariation J (x • V) = x • metricVariation J V := by
  funext i p
  have hd := ((hV.differentiable (by simp) p).hasFDerivAt.const_smul x).fderiv
  have hu : du (x • V) p = x • du V p := by rw [du, hd]; rfl
  have ha : da (x • V) p = x • da V p := by rw [da, hd]; rfl
  fin_cases i <;> simp [metricVariation, hu, ha, dotProduct_smul] <;> ring

private theorem pd_smul_scalar {f : Scalar} (hf : ContDiff ℝ ∞ f)
    (x : ℝ) (l : List Bool) : pd l (x • f) = x • pd l f := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    have hs : diff i (x • f) = x • diff i f := by
      funext p
      unfold diff
      rw [((hf.differentiable (by simp) p).hasFDerivAt.const_smul x).fderiv]
      rfl
    rw [pd_cons, hs, ih (diff_smooth hf i), pd_cons]

theorem SurfaceControl.smul (hv : SurfaceControl A C V) (x : ℝ) (ha : 1 ≤ A) :
    SurfaceControl A (3 * |x| * C) (x • V) := by
  intro i l hl
  change Control A _ (pd l (x • (fun p => V p i)))
  rw [pd_smul_scalar (contDiff_pi.mp hv.smooth i)]
  exact (hv i l hl).const_mul x ha

theorem TensorControl.smul (hh : TensorControl A C h) (x : ℝ) (ha : 1 ≤ A) :
    TensorControl A (3 * |x| * C) (x • h) :=
  fun i => (hh i).const_mul x ha

private theorem control_dot {U W : Surface} (hA : 1 ≤ A)
    (hu : ∀ j, Control A C (fun p => U p j))
    (hw : ∀ j, Control A C (fun p => W p j)) :
    Control A (36*C^2) (fun p => U p ⬝ᵥ W p) := by
  have hm (j : Fin 4) := (hu j).mul (hw j) hA
  have ht := (((hm 0).add (hm 1)).add (hm 2)).add (hm 3)
  simp only [dotProduct, Fin.sum_univ_four]
  exact ht.mono (by nlinarith [sq_nonneg C])

theorem metric_control (hA : 1 ≤ A) (hv : SurfaceControl A C V) :
    TensorControl A (36*C^2) (metric V) := by
  have hu (j : Fin 4) : Control A C (fun p => du V p j) := by
    simp_rw [du_apply hv.smooth]
    exact hv j [false] (by decide)
  have ha (j : Fin 4) : Control A C (fun p => da V p j) := by
    simp_rw [da_apply hv.smooth]
    exact hv j [true] (by decide)
  intro i
  fin_cases i
  · exact control_dot hA hu hu
  · exact control_dot hA hu ha
  · exact control_dot hA ha ha

theorem metric_invariant (hJ : ContDiff ℝ ∞ J) (he : IsEquivariant J) :
    IsInvariant (metric J) := by
  intro p i
  have hu (j : Fin 4) := du_reflect_apply hJ (fun x => he x j) p
  have ha (j : Fin 4) := da_reflect_apply hJ (fun x => he x j) p
  fin_cases i <;> norm_num [metric, dotProduct, ← Finset.sum_neg_distrib] <;>
    apply Finset.sum_congr rfl <;> intro j _ <;>
    simp only [hu, ha] <;> by_cases hj : j = 1 <;> simp [reflectionSign, hj]

theorem metric_periodic (hp : IsPeriodic J) (i : Fin 3) : IsPeriodic (metric J i) := by
  intro u θ
  change metric J i (turn (u, θ)) = metric J i (u, θ)
  fin_cases i <;> simp [metric, hp.du.turn_eq, hp.da.turn_eq]

end HyperbolicSpace.Annulus
