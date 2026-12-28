import HyperbolicSpace.Definitions
import Manuscript.ProjectionEstimate

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! # The global change of parameters in §4 -/

noncomputable section
open Filter Topology
open scoped NNReal
namespace IndependentGraph

private theorem derivative_injective {G : Plane → Plane} {K : ℝ≥0}
    (hG : Differentiable ℝ G) (hsep : AntilipschitzWith K G)
    (p : Plane) : Function.Injective (fderiv ℝ G p) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have hb : ‖v‖ ≤ (K : ℝ) * ‖fderiv ℝ G p v‖ := by
    apply ge_of_tendsto (((hG p).hasFDerivAt.lim_real v).norm.const_mul (K : ℝ))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h := hsep.le_mul_norm_sub (p + t⁻¹ • v) p
    rw [add_sub_cancel_left] at h
    calc
      ‖v‖ = ‖t‖ * ‖t⁻¹ • v‖ := by rw [← norm_smul, smul_inv_smul₀ ht.ne']
      _ ≤ ‖t‖ * ((K : ℝ) * ‖G (p + t⁻¹ • v) - G p‖) :=
        mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ = (K : ℝ) * ‖t • (G (p + t⁻¹ • v) - G p)‖ := by rw [norm_smul, mul_left_comm]
  rw [hv,norm_zero,mul_zero] at hb
  exact norm_le_zero_iff.mp hb

private theorem smooth_inverse {P R : Plane → Plane} {K : ℝ≥0}
    (hd : ContDiff ℝ 1 P) (hl : Function.LeftInverse R P) (hr : Function.RightInverse R P)
    (hb : AntilipschitzWith K P) : ContDiff ℝ 1 R := by
  let e : Plane ≃ₜ Plane := ⟨⟨P,R,hl,hr⟩,hd.continuous,(hb.to_rightInverse hr).continuous⟩
  have hi (x : Plane) := derivative_injective (hd.differentiable le_rfl) hb x
  have onto (x : Plane) : Function.Surjective (fderiv ℝ P x) :=
    LinearMap.surjective_of_injective (f := (fderiv ℝ P x).toLinearMap) (hi x)
  let L (x : Plane) : Plane ≃L[ℝ] Plane := ContinuousLinearEquiv.ofBijective
    (fderiv ℝ P x) (LinearMap.ker_eq_bot.mpr (hi x)) (LinearMap.range_eq_top.mpr (onto x))
  exact e.contDiff_symm (f₀' := L) (fun x => (hd.differentiable le_rfl x).hasFDerivAt) hd

theorem conjugated_of_estimate {B : Plane → Plane} {F : Family}
    (hB : BaseData B) (hF : ProjectedEstimate B F) : Conjugated B F := by
  obtain ⟨hB,R,hl,hr,K,hK⟩ := hB
  let M := K + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (zero_le K) zero_lt_one
  have hR : LipschitzWith M R := hK.weaken le_self_add
  have hdR := smooth_inverse hB hl hr (hR.to_rightInverse hl)
  let ε : ℝ≥0 := M⁻¹ / 8
  let δ := (ε+ε) * M
  have hε : 0 < (ε : ℝ) := NNReal.coe_pos.mpr (div_pos (inv_pos.mpr hM) (by norm_num))
  have hδ : (δ:ℝ) < 1/2 := by
    have hM' := NNReal.coe_pos.mpr hM
    simp only [δ,ε,NNReal.coe_mul,NNReal.coe_add,NNReal.coe_div,NNReal.coe_inv,NNReal.coe_ofNat]
    field_simp
    linarith
  have hsmall : ε+ε < M⁻¹ := by
    have hi : 0 < ((M⁻¹ : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (inv_pos.mpr hM)
    rw [← NNReal.coe_lt_coe, NNReal.coe_add]
    simp only [ε, NNReal.coe_div, NNReal.coe_ofNat]
    linarith
  refine ⟨R,hl,hr,hdR,ε,hε,δ,hδ,?_⟩
  intro L hL
  obtain ⟨C, _, hC⟩ := hF L hL
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (ε : ℝ))
  refine ⟨max 1 n, le_max_left .., ?_⟩
  intro N hN H hH
  have hN₁ := (le_max_left 1 n).trans hN
  have hN₂ : (n : ℝ) ≤ N := Nat.cast_le.mpr ((le_max_right 1 n).trans hN)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N from hN₁)
  have hbound := (div_le_comm₀ hNpos hε).mpr (hn.le.trans hN₂)
  obtain ⟨hFN, hder⟩ := hC N hN₁
  have herr := projectedError_lipschitz hB hFN (fun p => (hder p).trans hbound) hH
  let G := project ∘ (F L N + H)
  have hdπ : ContDiff ℝ 1 project :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 4)).prod (EuclideanSpace.proj 1)).contDiff
  have hdG : ContDiff ℝ 1 G := hdπ.comp (hFN.add hH.1)
  have hsep := (hR.to_rightInverse hl).add_sub_lipschitzWith herr hsmall
  have hsur := surjective_of_small_error hr hR hM herr hsmall
  obtain ⟨S,hSl,hSr⟩ := Function.bijective_iff_has_inverse.mp
    (show Function.Bijective G from ⟨hsep.injective,hsur⟩)
  have hdS := smooth_inverse hdG hSl hSr hsep
  refine ⟨?_,hdG.comp hdR,B ∘ S,fun x => ?_,fun y => ?_,hB.comp hdS⟩
  · have he : G ∘ R - id = (G - B) ∘ R := by
      funext x
      change G (R x) - x = G (R x) - B (R x)
      rw [hr x]
    exact he.symm ▸ (herr.comp hR)
  · change B (S (G (R x))) = x
    rw [hSl _,hr x]
  · change G (R (B (S y))) = y
    rw [hl _,hSr y]

end IndependentGraph

namespace IndependentApproximation

theorem conjugated_of_expansion {c Ω : ℝ} {χ lam : ℝ → ℝ}
    (hc : 0 < c) (hc1 : c < 1) (P : ℕ → ℕ → Expansion)
    (h : ∀ L : ℕ, 2 ≤ L →
      (∀ N : ℕ, 1 ≤ N → ansatz c Ω χ lam L N (P L N)) ∧
        profileBounds L (P L) ∧ slowBounds c (P L)) :
    IndependentGraph.Conjugated
      (IndependentGraph.shortPlane (fun t => (Γ c t 0, Γ c t 1)) c)
      (fun L N => (P L N).F) :=
  IndependentGraph.conjugated_of_estimate (seed_baseData hc hc1)
    (projectedEstimate_of_expansion hc hc1 P h)

end IndependentApproximation
