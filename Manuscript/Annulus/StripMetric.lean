import Manuscript.Annulus.Exponential
import HyperbolicSpace.Extend

/-! Section 11. The strip coordinates restore the physical metric and
period. Only points interior to the annulus are used for rescaling. -/
noncomputable section
open Set Filter
open scoped ContDiff Topology Real
open HyperbolicSpace.Annulus HyperbolicSpace.Blocks HyperbolicSpace.Blocks.Extension

namespace Manuscript.Annular
open private scaled_metric_algebra back_deriv rescale_period from HyperbolicSpace.Rescale

variable {U B T d ε : ℝ} {G : Surface}

theorem nearOne.pos {N : ℕ} {τ : ℝ} {f : ℝ → ℝ} (hn : nearOne U N τ f) (hτ : τ ≤ 1/2)
    {u : ℝ} (hu : u ∈ Icc 0 U) : 0 < f u := by
  have h := hn.2 0 (Nat.zero_le _) u hu
  rw [iteratedDerivWithin_zero,Real.norm_eq_abs] at h
  linarith [(abs_lt.mp h).1]

theorem radialWeight_sq {u : ℝ} (h : 0 < radialWeight B ε u) :
    radialWeight B ε u ^ 2 = 1 - B * ε^2 * Real.exp (2*ε*u) :=
  Real.sq_sqrt (Real.sqrt_pos.mp h).le

theorem angularWeight_sq (ε u : ℝ) :
    angularWeight ε u ^ 2 = Real.exp (2*ε*u) := by
  rw [angularWeight,sq,← Real.exp_add,← two_mul,mul_assoc]

/-- An arbitrary periodic representative outside the closed interval.
Smoothness is used only on its interior, strictly beyond both cuts. -/
def representative (U : ℝ) (G : Surface) (p : Plane) := if p.1 ∈ Icc 0 U then G p else 0

theorem interior_germ {p : Plane} (hp : p.1 ∈ Ioo 0 U) :
    representative U G =ᶠ[𝓝 p] G := by
  filter_upwards [continuousAt_fst.eventually (Ioo_mem_nhds hp.1 hp.2)] with y hy
  exact if_pos (Ioo_subset_Icc_self hy)

theorem rescaled_period (hd : 0 < d) (T ε : ℝ) (hp : periodicOn U G) :
    Period d (rescale T ε d (representative U G)) := by
  apply rescale_period T ε hd
  intro u θ
  by_cases hu : u ∈ Icc 0 U
  · simp only [representative, if_pos hu, hp u hu]
  · simp only [representative, if_neg hu]

private theorem scaled_deriv_at (T ε d : ℝ) (p v : Plane)
    (hG : ContDiffAt ℝ ∞ G (coords T ε d p)) :
    fderiv ℝ (rescale T ε d G) p v =
      ε • fderiv ℝ G (coords T ε d p) (v.1 / ε, v.2 / d) := by
  have ht := (back_deriv T ε p.1).comp_hasFDerivAt (𝕜 := ℝ) (f := Prod.fst) p hasFDerivAt_fst
  have hx := ((hasDerivAt_id' p.2).div_const d).comp_hasFDerivAt (𝕜 := ℝ)
    (f := Prod.snd) p hasFDerivAt_snd
  have hd := ht.prodMk hx
  have he := ((hG.differentiableAt (by simp)).hasFDerivAt.comp p hd).const_smul ε
  change fderiv ℝ (ε • (G ∘ coords T ε d)) p v = _
  have hr : HasFDerivAt (ε • (G ∘ coords T ε d))
      (ε • (fderiv ℝ G (coords T ε d p)).comp
        (((1 / ε) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((1 / d) • ContinuousLinearMap.snd ℝ ℝ ℝ))) p := he
  rw [hr.fderiv]
  simp [div_eq_mul_inv, mul_comm]

theorem interior_fits (hd : 0 < d) (hε : 0 < ε) (he : ε = d * Real.exp T)
    (hG : warpedOn U (radialWeight B ε) (angularWeight ε) G)
    (hρ : ∀ u ∈ Icc 0 U, 0 < radialWeight B ε u)
    (p : Plane) (hp : back T ε p.1 ∈ Ioo 0 U) :
    Fits B d (rescale T ε d (representative U G)) p := by
  let y := coords T ε d p
  have hy : y ∈ strip U := ⟨Ioo_subset_Icc_self hp,mem_univ _⟩
  have hn : strip U ∈ 𝓝 y := prod_mem_nhds (Icc_mem_nhds hp.1 hp.2) univ_mem
  have hr : representative U G =ᶠ[𝓝 y] G := interior_germ hp
  have hs : ContDiffAt ℝ ∞ (representative U G) (coords T ε d p) := (hG.1.contDiffAt hn).congr_of_eventuallyEq hr
  have hc : ContDiff ℝ ∞ (coords T ε d) := by unfold coords back; fun_prop
  refine ⟨((hs.comp p hc.contDiffAt).const_smul ε),fun v w => ?_⟩
  have hm := (hG.2 y hy).1
  unfold warpedMetric at hm
  rw [fderivWithin_of_mem_nhds hn,← hr.fderiv_eq,radialWeight_sq (hρ y.1 hy.1),
    angularWeight_sq] at hm
  rw [scaled_deriv_at _ _ _ _ _ hs,scaled_deriv_at _ _ _ _ _ hs,smul_dotProduct,
    dotProduct_smul,hm,smul_eq_mul,smul_eq_mul]
  exact scaled_metric_algebra T p.1 B v.1 w.1 v.2 w.2 hd hε he

end Manuscript.Annular
