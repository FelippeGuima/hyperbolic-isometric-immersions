import Manuscript.Relative.ScalarTame
import Manuscript.Relative.Flat

/-! # Differentiation and the ideal of flat fields in §8 -/

noncomputable section
open Set
open scoped ContDiff
namespace Manuscript.Relative

variable {a b : ℝ}

theorem flat_mul (h : a < b) {f g : Plane → ℝ} (hf : smoothCylinder a b f)
    (hg : smoothCylinder a b g) (hz : flat a b f) :
    flat a b (fun p => f p * g p) := by
  intro u hu θ n
  have hp : (u,θ) ∈ strip a b := by
    change u ∈ Icc a b
    rcases hu with rfl | rfl <;> exact ⟨by linarith,by linarith⟩
  apply norm_le_zero_iff.mp
  refine (norm_iteratedFDerivWithin_mul_le hf.1 hg.1 (strip_uniqueDiff h) hp
    (WithTop.coe_le_coe.mpr le_top)).trans ?_
  simp [hz u hu θ]

theorem norm_apply_direction (v : Plane) : ‖ContinuousLinearMap.apply ℝ ℝ v‖ ≤ ‖v‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro l
  rw [ContinuousLinearMap.apply_apply, mul_comm]
  exact l.le_opNorm v

private theorem partial_smooth (h : a < b) (v : Plane) (f : scalars a b) :
    smoothCylinder a b (fun p => fderivWithin ℝ f.val (strip a b) p v) := by
  refine ⟨(((scalar_smooth f).1.fderivWithin (strip_uniqueDiff h) (m := ∞) (by simp)).clm_apply
    contDiffOn_const),?_⟩
  intro p hp
  have hp' : (p.1,p.2+2*Real.pi) ∈ strip a b := hp
  have he : iteratedFDerivWithin ℝ 1 f.val (strip a b) (p.1,p.2+2*Real.pi) =
      iteratedFDerivWithin ℝ 1 f.val (strip a b) p := by
    rw [strip_eq_band]
    exact Seeley.angular_jet (scalar_seeley f).2 1 p.1 hp p.2
  have hv := congrArg (fun L : Plane[×1]→L[ℝ] ℝ => L (fun _ => v)) he
  simpa only [iteratedFDerivWithin_one_apply (strip_uniqueDiff h _ hp'),
    iteratedFDerivWithin_one_apply (strip_uniqueDiff h p hp)] using hv

def «partial» (h : a < b) (v : Plane) : scalars a b →ₗ[ℝ] scalars a b where
  toFun f := ⟨zeroExtend a b (fun p => fderivWithin ℝ f.val (strip a b) p v),
    zeroExtend_scalar (partial_smooth h v f)⟩
  map_add' f g := by
    apply scalar_ext
    intro p hp
    dsimp only [Submodule.coe_add,Pi.add_apply]
    rw [zeroExtend_eq _ hp,zeroExtend_eq _ hp,zeroExtend_eq _ hp,
      fderivWithin_add (strip_uniqueDiff h p hp)
        ((scalar_smooth f).1.differentiableOn (by simp) p hp)
        ((scalar_smooth g).1.differentiableOn (by simp) p hp)]
    rfl
  map_smul' c f := by
    apply scalar_ext
    intro p hp
    dsimp only [Submodule.coe_smul_of_tower,Pi.smul_apply,RingHom.id_apply]
    rw [zeroExtend_eq _ hp,zeroExtend_eq _ hp,
      fderivWithin_const_smul (strip_uniqueDiff h p hp)
        ((scalar_smooth f).1.differentiableOn (by simp) p hp)]
    rfl

theorem partial_apply (h : a < b) (v : Plane) (f : scalars a b) {p : Plane}
    (hp : p ∈ strip a b) :
    («partial» h v f).val p = fderivWithin ℝ f.val (strip a b) p v :=
  zeroExtend_eq (fun q => fderivWithin ℝ f.val (strip a b) q v) hp

theorem partial_jet_bound (h : a < b) (v : Plane) (f : scalars a b) (i : ℕ)
    {p : Plane} (hp : p ∈ strip a b) :
    ‖iteratedFDerivWithin ℝ i («partial» h v f).val (strip a b) p‖ ≤
      ‖v‖ * ‖iteratedFDerivWithin ℝ (i+1) f.val (strip a b) p‖ := by
  let L := ContinuousLinearMap.apply ℝ ℝ v
  have he : EqOn («partial» h v f).val (L ∘ fderivWithin ℝ f.val (strip a b)) (strip a b) :=
    fun _ hq => partial_apply h v f hq
  have hd := (scalar_smooth f).1.fderivWithin (strip_uniqueDiff h) (m := ∞) (by simp)
  rw [iteratedFDerivWithin_congr he hp i, L.iteratedFDerivWithin_comp_left
    (hd p hp) (strip_uniqueDiff h) hp (WithTop.coe_le_coe.mpr le_top),
    ← norm_iteratedFDerivWithin_fderivWithin (strip_uniqueDiff h) hp]
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul_of_nonneg_right (norm_apply_direction v) (norm_nonneg _))

theorem partial_bound (h : a < b) (v : Plane) (k : ℕ) (f : scalars a b) :
    (scalarGrading h).norm k («partial» h v f) ≤ ‖v‖ * (scalarGrading h).norm (k+1) f := by
  have hb := (scalarGrading h).bound (k+1) f
  refine Grading.upper.le ⟨mul_nonneg (norm_nonneg _) hb.1,fun i hi p hp => ?_⟩
  exact (partial_jet_bound h v f i hp).trans
    (mul_le_mul_of_nonneg_left (hb.2 _ (Nat.succ_le_succ hi) p hp) (norm_nonneg _))

theorem partial_flat (h : a < b) (v : Plane) (f : scalars a b) (hz : flat a b f.val) :
    («partial» h v f).val ∈ flatFields a b := by
  refine mem_flatFields.mpr ⟨(«partial» h v f).property,?_⟩
  intro u hu θ n
  have hp : (u,θ) ∈ strip a b := by
    change u ∈ Icc a b
    rcases hu with rfl | rfl <;> exact ⟨by linarith,by linarith⟩
  apply norm_le_zero_iff.mp
  exact (partial_jet_bound h v f n hp).trans (by rw [hz u hu θ, norm_zero, mul_zero])

end Manuscript.Relative
