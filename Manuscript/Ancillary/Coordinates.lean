import HyperbolicSpace.Definitions
import Manuscript.Cyclic.Radii
import Manuscript.Ancillary.Revolution

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! The upper-half-space coordinate change and the necessity of the cyclic
scaling in §11. Here r is the number of horizontal variables. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff Real
open HyperbolicSpace HyperbolicSpace.Blocks
namespace Manuscript.Cyclic
variable {r n : ℕ}

def fromHalf (p : Point r) : Point r := (-Real.log p.1,p.2)

theorem toHalf_smooth (r : ℕ) : ContDiff ℝ ∞ (toHalf (r := r)) :=
  contDiff_fst.neg.exp.prodMk contDiff_snd

theorem fromHalf_smooth {p : Point r} (hp : 0 < p.1) :
    ContDiffAt ℝ ∞ fromHalf p :=
  (contDiffAt_fst.log hp.ne').neg.prodMk contDiffAt_snd

theorem toHalf_bijective (r : ℕ) : BijOn (toHalf (r := r)) univ {p | 0 < p.1} := by
  have hi : Function.LeftInverse (fromHalf (r := r)) toHalf :=
    fun p => by simp [toHalf,fromHalf]
  exact ⟨fun p _ => Real.exp_pos _,hi.injective.injOn,fun p hp =>
    ⟨fromHalf p,mem_univ _,by simp [toHalf,fromHalf,Real.exp_log (show 0 < p.1 from hp)]⟩⟩

theorem toHalf_metric (p v w : Point r) :
    halfMetric (toHalf p) (fderiv ℝ toHalf p v) (fderiv ℝ toHalf p w) = metric p v w := by
  have hd := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).neg.exp).prodMk hasFDerivAt_snd
  simp only [Pi.neg_apply] at hd
  unfold toHalf
  rw [hd.fderiv]
  simp only [halfMetric,metric,ContinuousLinearMap.prod_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.neg_apply,
    smul_eq_mul,Real.exp_neg,two_mul,Real.exp_add]
  field_simp
  change v.1*w.1+Real.exp p.1^2*(∑ i,v.2 i*w.2 i) = _
  ring

theorem D_isometric (L : ℝ) (p v w : Point r) :
    metric (D r L p) (fderiv ℝ (D r L) p v) (fderiv ℝ (D r L) p w) = metric p v w := by
  have he (x : Point r) : fderiv ℝ (D r L) p x =
      ∑ i, frameCoeff p x i • basisVector (D r L p) (cycle r i) := by
    simpa only [map_sum,map_smul,D_frame] using
      congrArg (fderiv ℝ (D r L) p) (sum_frameCoeff p x).symm
  have hcoeff (x : Point r) (i : Axis r) :
      frameCoeff (D r L p) (fderiv ℝ (D r L) p x) (cycle r i) = frameCoeff p x i := by
    rw [he]
    cases i with
    | none => simp [frameCoeff,Prod.fst_sum,basisVector,cycle,Fintype.sum_option]
    | some i =>
      simp [frameCoeff,Prod.snd_sum,basisVector,cycle,Fintype.sum_option,Finset.sum_apply,
        mul_ite,Real.exp_neg]
      field_simp
  rw [metric_eq_sum,metric_eq_sum,← Equiv.sum_comp (cycle r)]
  exact Finset.sum_congr rfl fun i _ => by rw [hcoeff,hcoeff]

/-- One winding changes the product by exactly d^r / 3. -/
theorem product_after_turn (d : ℝ) (a : Fin (n+1) → ℝ) :
    (∏ i, d * (if i = 0 then a i / 3 else a i)) = d^(n+1)/3 * ∏ i, a i := by
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ (0 : Fin (n+1))),
    ← Finset.prod_erase_mul _ a (Finset.mem_univ (0 : Fin (n+1)))]
  have he : (∏ i ∈ Finset.univ.erase (0 : Fin (n+1)), if i = 0 then a i/3 else a i) =
      ∏ i ∈ Finset.univ.erase (0 : Fin (n+1)), a i :=
    Finset.prod_congr rfl (fun i hi => if_neg (Finset.mem_erase.mp hi).1)
  rw [he,if_pos rfl]
  ring

theorem product_necessity (d : ℝ) (a : Fin (n+1) → ℝ) (ha : ∀ i, 0 < a i)
    (e : Equiv.Perm (Fin (n+1)))
    (h : ∀ i, d * (if i = 0 then a i / 3 else a i) = a (e i)) : d^(n+1) = 3 := by
  have hp := product_after_turn d a
  simp only [h,Equiv.prod_comp] at hp
  have hn : 0 < ∏ i, a i := Finset.prod_pos fun i _ => ha i
  have h' : d^(n+1)/3 = 1 := mul_right_cancel₀ hn.ne' (hp.symm.trans (one_mul _).symm)
  linarith

theorem width_necessity (L : ℝ) (a : Fin (n+1) → ℝ) (ha : ∀ i, 0 < a i)
    (e : Equiv.Perm (Fin (n+1)))
    (h : ∀ i, Real.exp L * (if i = 0 then a i / 3 else a i) = a (e i)) :
    L = width (n+1) := by
  have hp := product_necessity _ a ha e h
  rw [← Real.exp_nat_mul] at hp
  rw [width,← hp,Real.log_exp,mul_div_cancel_left₀ _ (by positivity)]

theorem factor_eq_rpow (n : ℕ) : factor (n+1) = (3:ℝ) ^ (1 / (↑(n+1:ℕ):ℝ)) := by
  rw [factor,width,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<3)]
  congr 1
  ring

theorem scale_formula (i : Fin (n+1)) :
    scale i = (factor (n+1) ^ i.val)⁻¹ := by
  rw [scale,neg_mul,Real.exp_neg,factor,Real.exp_nat_mul]

theorem low_dimensional_gap {a : ℝ} (ha : 0 < a) :
    passive 0 = 0 ∧ width 1 = Revolution.critical a 1 - Revolution.critical a 0 :=
  ⟨two_dimensional.1,two_dimensional.2.trans (Revolution.critical_gap ha).symm⟩

end Manuscript.Cyclic
