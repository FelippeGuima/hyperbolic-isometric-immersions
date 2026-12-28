import Manuscript.Join.Convergence

/-! The uncorrected metric defect is a smooth invariant symmetric tensor.
The relative correction extended by zero preserves the exterior ribbon germs. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff Real
open HyperbolicSpace.Annulus

namespace Manuscript.Join

variable {J K : Surface} {p : Plane} {a b : ℝ}

def defect (J : Surface) (p : Plane) : Relative.Tensor := unitMetric - gram J p

theorem defect_zero (hm : ∀ p, flatMetric J p) : defect J = 0 := by
  funext p
  exact sub_eq_zero.mpr (gram_eq_unit_iff.mpr (hm p)).symm

theorem defect_congr (e : K =ᶠ[𝓝 p] J) : defect K =ᶠ[𝓝 p] defect J := by
  filter_upwards [e.fderiv (𝕜 := ℝ)] with q hq
  unfold defect gram
  rw [hq]

theorem defect_flat (H : ∀ u, u = a ∨ u = b → ∀ t, defect J =ᶠ[𝓝 (u,t)] 0) :
    Relative.flat a b (defect J) := by
  intro u hu t n
  have e := H u hu t
  rw [(e.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq e.eq_of_nhds]
  exact congrFun iteratedFDerivWithin_zero_fun _

theorem defect_family_at {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} (f : X → Surface) (h : ContDiffAt ℝ ∞ (Function.uncurry f) (x,p)) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun q => defect (f q))) (x,p) := by
  have hd (i : Fin 2) (j : Fin 4) : ContDiffAt ℝ ∞ (fun q : X × Plane =>
      fderiv ℝ (f q.1) q.2 (Relative.axis i) j) (x,p) :=
    contDiffAt_pi.mp ((partial_smooth f h).clm_apply contDiffAt_const) j
  refine contDiffAt_pi.mpr (fun i => contDiffAt_pi.mpr (fun j => ?_))
  change ContDiffAt ℝ ∞ (fun q : X × Plane => unitMetric i j -
    ∑ r, fderiv ℝ (f q.1) q.2 (Relative.axis i) r *
      fderiv ℝ (f q.1) q.2 (Relative.axis j) r) (x,p)
  exact contDiffAt_const.sub (ContDiffAt.sum (fun r _ => (hd i r).mul (hd j r)))

theorem defect_smooth (hj : ContDiff ℝ ∞ J) : ContDiff ℝ ∞ (defect J) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  have hs := defect_family_at (x := (0:ℝ)) (p := p) (fun _ => J)
    (hj.contDiffAt.comp _ contDiffAt_snd)
  exact hs.comp p (contDiffAt_const.prodMk contDiffAt_id)

theorem defect_periodic (hp : IsPeriodic J) : IsPeriodic (defect J) := by
  intro u t
  have hd : fderiv ℝ J (u,t+2*π) = fderiv ℝ J (u,t) := derivative_periodic hp u t
  change defect J (u,t+2*π) = defect J (u,t)
  unfold defect gram
  rw [hd]

theorem gram_reflect (hs : ContDiff ℝ ∞ J) (he : IsEquivariant J)
    (p : Plane) (i j : Fin 2) :
    gram J (Relative.reflect p) i j = Relative.sign i * Relative.sign j * gram J p i j := by
  have hd (k : Fin 2) (r : Fin 4) :
      fderiv ℝ J (Relative.reflect p) (Relative.axis k) r =
      Relative.sign k * reflectionSign r * fderiv ℝ J p (Relative.axis k) r := by
    fin_cases k
    · change du J (reflect p) r = 1 * reflectionSign r * du J p r
      rw [du_reflect_apply hs (fun x => he x r),one_mul]
    · change da J (reflect p) r = -1 * reflectionSign r * da J p r
      rw [da_reflect_apply hs (fun x => he x r),neg_one_mul]
  unfold gram dotProduct
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [hd,hd]
  unfold reflectionSign
  split <;> ring

theorem defect_invariant (hs : ContDiff ℝ ∞ J) (he : IsEquivariant J) :
    Relative.invariantSymmetric a b (defect J) := by
  intro p _ i j
  simp only [defect,Pi.sub_apply]
  constructor
  · simp [unitMetric,gram,eq_comm, dotProduct_comm]
  · rw [gram_reflect hs he,mul_sub]
    congr 1
    fin_cases i <;> fin_cases j <;> norm_num [unitMetric,Relative.sign]

theorem cylinder_of_periodic {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Plane → Y} (hs : ContDiff ℝ ∞ f) (hp : IsPeriodic f) :
    Relative.smoothCylinder a b f :=
  ⟨hs.contDiffOn,fun p _ => hp p.1 p.2⟩

theorem conjugate_coord (x : Vec) (i : Fin 4) :
    Relative.conjugate x i = reflectionSign i * x i := by
  simp only [Relative.conjugate, reflectionSign]
  split <;> simp

theorem equivariant_of_global (he : IsEquivariant J) : Relative.equivariant a b J :=
  fun p _ => funext (fun i => (he p i).trans (conjugate_coord _ _).symm)

end Manuscript.Join
