import HyperbolicSpace.LinearSymmetry

/-! The three metric entries, first variation and exact Taylor polynomial
on smooth representatives of the annular data. -/

noncomputable section
open scoped ContDiff Matrix
open HyperbolicSpace.Annulus
namespace Manuscript.Relative

def metricEntries (J : Surface) : HyperbolicSpace.Annulus.Tensor :=
  ![fun p => du J p ⬝ᵥ du J p, fun p => du J p ⬝ᵥ da J p, fun p => da J p ⬝ᵥ da J p]

variable {J H K V : Surface}

private theorem du_add (hj : ContDiff ℝ ∞ J) (hv : ContDiff ℝ ∞ V) (p) :
    du (J+V) p = du J p + du V p := by
  unfold du
  rw [fderiv_add (hj.differentiable (by simp) p) (hv.differentiable (by simp) p)]
  rfl

private theorem da_add (hj : ContDiff ℝ ∞ J) (hv : ContDiff ℝ ∞ V) (p) :
    da (J+V) p = da J p + da V p := by
  unfold da
  rw [fderiv_add (hj.differentiable (by simp) p) (hv.differentiable (by simp) p)]
  rfl

private theorem du_smul (J : Surface) (t : ℝ) (p) : du (t • J) p = t • du J p := by
  unfold du
  rw [congrFun (fderiv_const_smul_of_field (𝕜 := ℝ) (f := J) t) p]
  rfl

private theorem da_smul (J : Surface) (t : ℝ) (p) : da (t • J) p = t • da J p := by
  unfold da
  rw [congrFun (fderiv_const_smul_of_field (𝕜 := ℝ) (f := J) t) p]
  rfl

theorem variation_sub (hj : ContDiff ℝ ∞ J) (hv : ContDiff ℝ ∞ V) (K : Surface) :
    metricVariation (J+V) K - metricVariation J K = metricVariation V K := by
  funext i p
  fin_cases i <;>
    simp [metricVariation,du_add hj hv,da_add hj hv,add_dotProduct] <;> ring

theorem variation_linear (J : Surface) (hh : ContDiff ℝ ∞ H) (hk : ContDiff ℝ ∞ K) (t : ℝ) :
    metricVariation J (t • H + K) = t • metricVariation J H + metricVariation J K := by
  have ht : ContDiff ℝ ∞ (t • H) := hh.const_smul t
  funext i p
  fin_cases i <;>
    simp [metricVariation,du_add ht hk,da_add ht hk,
      du_smul,da_smul,dotProduct_add,dotProduct_smul] <;> ring

theorem metric_taylor (hj : ContDiff ℝ ∞ J) (hv : ContDiff ℝ ∞ V) (t : ℝ) :
    metricEntries (J + t • V) = metricEntries J + t • metricVariation J V +
      (t^2) • metricEntries V := by
  have ht : ContDiff ℝ ∞ (t • V) := hv.const_smul t
  funext i p
  fin_cases i <;>
    simp [metricEntries,metricVariation,du_add hj ht,da_add hj ht,
      du_smul,da_smul,dotProduct_add,add_dotProduct,dotProduct_smul,smul_dotProduct,
      dotProduct_comm (du V p) (du J p),dotProduct_comm (du V p) (da J p),
      dotProduct_comm (da V p) (da J p)] <;> ring

theorem metric_expand (hj : ContDiff ℝ ∞ J) (hv : ContDiff ℝ ∞ V) :
    metricEntries (J+V) - metricEntries J = metricVariation J V + metricEntries V := by
  have ht := metric_taylor hj hv 1
  simp only [one_pow, one_smul] at ht
  rw [ht]
  abel

private theorem du_parity (hj : ContDiff ℝ ∞ J) (he : IsEquivariant J) (p) (i) :
    du J (HyperbolicSpace.Annulus.reflect p) i = reflectionSign i * du J p i :=
  du_reflect_apply hj (fun q => he q i) p

private theorem da_parity (hj : ContDiff ℝ ∞ J) (he : IsEquivariant J) (p) (i) :
    da J (HyperbolicSpace.Annulus.reflect p) i = -reflectionSign i * da J p i :=
  da_reflect_apply hj (fun q => he q i) p

theorem metric_invariant (hj : ContDiff ℝ ∞ J) (he : IsEquivariant J) :
    IsInvariant (metricEntries J) := by
  intro p i
  fin_cases i <;>
    simp [metricEntries,dotProduct,Fin.sum_univ_four,du_parity hj he,da_parity hj he,
      reflectionSign]
  ring

theorem variation_invariant (hj : ContDiff ℝ ∞ J) (he : IsEquivariant J)
    (hv : ContDiff ℝ ∞ V) (hev : IsEquivariant V) :
    IsInvariant (metricVariation J V) := by
  intro p i
  fin_cases i <;>
    simp [metricVariation,dotProduct,Fin.sum_univ_four,du_parity hj he,da_parity hj he,
      du_parity hv hev,da_parity hv hev,reflectionSign]
  ring

end Manuscript.Relative
