import Manuscript.Prescribe.Patch

/-! The relative theorem will be applied only on the original flat strip.
The new metric defect vanishes on open neighborhoods of both boundary circles. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff Real
open HyperbolicSpace.Annulus
namespace Manuscript.Prescribe

variable {ι : Type} {L : Filter ι} {R W : ι → Profile} {ρ w : Profile}

theorem target_limit (hr : JetLimit L R ρ) (hw : JetLimit L W w) :
    JetLimit L (fun t => target (R t) (W t)) (target ρ w) := by
  have hx := JetLimit.fixed L (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (n := ∞))
  apply JetLimit.pi
  intro i
  apply JetLimit.pi
  intro j
  unfold target
  split_ifs
  · exact (hr.comp hx).post (u := fun x => x^2) (by fun_prop)
  · exact (hw.comp hx).post (u := fun x => x^2) (by fun_prop)
  · exact JetLimit.const _ _

def gramMap (A : Plane →L[ℝ] Vec) : Relative.Tensor :=
  fun i j => A (Relative.axis i) ⬝ᵥ A (Relative.axis j)

theorem gramMap_smooth : ContDiff ℝ ∞ gramMap := by
  refine contDiff_pi.mpr (fun i => contDiff_pi.mpr (fun j => ?_))
  have hc (m : Fin 2) (n : Fin 4) :
      ContDiff ℝ ∞ (fun A : Plane →L[ℝ] Vec => A (Relative.axis m) n) :=
    contDiff_pi.mp (ContinuousLinearMap.apply ℝ Vec (Relative.axis m)).contDiff n
  exact ContDiff.sum (s := Finset.univ) (fun n _ => (hc i n).mul (hc j n))

namespace Base
variable (b : Base)

def defect (ρ w : Profile) (p : Plane) := target ρ w p - Join.gram (b.patch ρ w) p

theorem defect_limit (hr : JetLimit L R ρ) (hw : JetLimit L W w) :
    JetLimit L (fun t => b.defect (R t) (W t)) (b.defect ρ w) :=
  (target_limit hr hw).sub ((b.patch_limit hr hw).derivMap.post gramMap_smooth)

theorem defect_smooth (hρ : goodProfile ρ) (hw : goodProfile w) :
    ContDiff ℝ ∞ (b.defect ρ w) :=
  (b.defect_limit (JetLimit.fixed (atTop : Filter ℕ) hρ.1) (JetLimit.fixed _ hw.1)).limitSmooth

theorem defect_periodic (ρ w : Profile) : IsPeriodic (b.defect ρ w) := by
  intro u t
  have hd : fderiv ℝ (b.patch ρ w) (u,t+2*π) = fderiv ℝ (b.patch ρ w) (u,t) :=
    Join.derivative_periodic (b.patch_periodic ρ w) u t
  change b.defect ρ w (u,t+2*π) = b.defect ρ w (u,t)
  unfold defect Join.gram
  rw [hd]
  rfl

theorem defect_invariant (hρ : goodProfile ρ) (hw : goodProfile w) :
    Relative.invariantSymmetric 0 b.T (b.defect ρ w) := by
  intro p _ i j
  simp only [defect,Pi.sub_apply]
  constructor
  · by_cases e : i = j
    · rw [e]
    · simp [target,Join.gram,e,Ne.symm e,dotProduct_comm]
  · rw [Join.gram_reflect (b.patch_smooth hρ.1 hw.1) (b.patch_equivariant ρ w),mul_sub]
    congr 1
    fin_cases i <;> fin_cases j <;> norm_num [target,Relative.sign,Relative.reflect]

theorem exact_germ (hρ : goodProfile ρ) (hw : goodProfile w)
    {p : Plane} {a : ℝ} {k : ℕ}
    (e : b.patch ρ w =ᶠ[𝓝 p] collar b.δ a k ρ w) :
    b.defect ρ w =ᶠ[𝓝 p] 0 := by
  filter_upwards [e.fderiv (𝕜 := ℝ)] with q hq
  change target ρ w q - Join.gram (b.patch ρ w) q = 0
  rw [sub_eq_zero,← collar_metric hρ hw b.δ a k q]
  unfold Join.gram
  rw [hq]

theorem defect_flat (hρ : goodProfile ρ) (hw : goodProfile w) :
    Relative.flat 0 b.T (b.defect ρ w) := by
  intro u hu t n
  have e : b.defect ρ w =ᶠ[𝓝 (u,t)] 0 := by
    rcases hu with ha|ha
    · exact b.exact_germ hρ hw (b.left_germ ρ w (p := (u,t)) ha.le)
    · exact b.exact_germ hρ hw (b.right_germ ρ w (p := (u,t)) ha.ge)
  rw [(e.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq e.eq_of_nhds]
  exact congrFun iteratedFDerivWithin_zero_fun _

theorem defect_one : EqOn (b.defect one one) 0 (Relative.strip 0 b.T) := by
  intro p hp
  change target one one p - Join.gram (b.patch one one) p = 0
  rw [target_one,b.patch_one,sub_eq_zero]
  exact (Join.gram_eq_unit_iff.mpr (b.valid p hp).1).symm

end Base
end Manuscript.Prescribe
