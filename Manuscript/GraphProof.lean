import Manuscript.GraphInput
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IndependentGraph
open Filter Topology
open scoped NNReal

/-- The norm on the plane is the maximum of the two coordinate norms. -/
theorem project_dist_le (x y : Space) : dist (project x) (project y) ≤ dist x y := by
  rw [Prod.dist_eq]
  exact max_le (PiLp.dist_apply_le x y 0) (PiLp.dist_apply_le x y 1)

/-- The two contributions to the error in the projection are Lipschitz by
the mean value inequality. No bound on the values of H is needed. -/
theorem projectedError_lipschitz {B : Plane → Plane} {F H : Plane → Space} {ε : ℝ≥0}
    (hB : ContDiff ℝ 1 B) (hF : ContDiff ℝ 1 F)
    (hder : ∀ p, ‖fderiv ℝ (fun u => project (F u) - B u) p‖ ≤ ε)
    (hH : Allowed ε H) : LipschitzWith (ε + ε) (project ∘ (F + H) - B) := by
  have hπ : Differentiable ℝ project :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).prod (EuclideanSpace.proj 1)).differentiable
  have h₁ : LipschitzWith ε (project ∘ F - B) :=
    lipschitzWith_of_nnnorm_fderiv_le
      ((hπ.comp (hF.differentiable le_rfl)).sub (hB.differentiable le_rfl))
      (fun p => NNReal.coe_le_coe.mp (hder p))
  have h₂ : LipschitzWith ε H := lipschitzWith_of_nnnorm_fderiv_le
    (hH.1.differentiable le_rfl) (fun p => NNReal.coe_le_coe.mp (hH.2 p))
  have h₃ : LipschitzWith ε (project ∘ H) := LipschitzWith.of_dist_le_mul
    fun x y => (project_dist_le (H x) (H y)).trans (h₂.dist_le_mul x y)
  have heq : project ∘ (F + H) - B = fun x => (project ∘ F - B) x + (project ∘ H) x := by
    funext x
    change project (F x) + project (H x) - B x = project (F x) - B x + project (H x)
    exact add_sub_right_comm _ _ _
  rw [heq]
  exact h₁.add h₃

/-- Solve P x = y by fixing x ↦ R (y - (P - B) x) on the complete plane. -/
theorem surjective_of_small_error {B R P : Plane → Plane} {M δ : ℝ≥0}
    (hright : Function.RightInverse R B) (hR : LipschitzWith M R) (hM : 0 < M)
    (herr : LipschitzWith δ (P - B)) (hsmall : δ < M⁻¹) : Function.Surjective P := by
  intro y
  have hδ : M * δ < 1 :=
    (mul_lt_mul_of_pos_left hsmall hM).trans_eq (mul_inv_cancel₀ hM.ne')
  have hstep : LipschitzWith δ (fun x => y - (P - B) x) := by
    simpa only [zero_add] using (LipschitzWith.const y).sub herr
  have hcontract : ContractingWith (M * δ) (R ∘ fun x => y - (P - B) x) :=
    ⟨hδ, hR.comp hstep⟩
  let x := ContractingWith.fixedPoint _ hcontract
  have hx : R (y - (P x - B x)) = x := hcontract.fixedPoint_isFixedPt
  have hb : y - (P x - B x) = B x := (hright _).symm.trans (congrArg B hx)
  exact ⟨x, by rw [sub_eq_iff_eq_add.mp hb, add_sub_cancel]⟩

/-- Passing the global separation estimate to the limit along each line
gives the same estimate for the derivative. -/
theorem fderiv_injective_of_separation {G : Plane → Space} {K : ℝ≥0}
    (hG : Differentiable ℝ G) (hsep : AntilipschitzWith K G)
    (p : Plane) : Function.Injective (fderiv ℝ G p) := by
  have hbound (v : Plane) : ‖v‖ ≤ (K : ℝ) * ‖fderiv ℝ G p v‖ := by
    apply ge_of_tendsto (((hG p).hasFDerivAt.lim_real v).norm.const_mul (K : ℝ))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h := hsep.le_mul_norm_sub (p + t⁻¹ • v) p
    rw [add_sub_cancel_left] at h
    calc
      ‖v‖ = ‖t‖ * ‖t⁻¹ • v‖ := by rw [← norm_smul, smul_inv_smul₀ ht.ne']
      _ ≤ ‖t‖ * ((K : ℝ) * ‖G (p + t⁻¹ • v) - G p‖) :=
        mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ = (K : ℝ) * ‖t • (G (p + t⁻¹ • v) - G p)‖ := by rw [norm_smul, mul_left_comm]
  intro u v huv
  have h := hbound (u - v)
  rw [map_sub, huv, sub_self, norm_zero, mul_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

/-- A surjective projection with a global lower bound gives all four
parts of the embedding conclusion and the graph over the entire plane. -/
theorem embedding_graph_of_projection
    {G : Plane → Space} {K : ℝ≥0} (hG : ContDiff ℝ 1 G)
    (hlower : AntilipschitzWith K (project ∘ G)) (honto : Function.Surjective (project ∘ G)) :
    ProperC1Embedding G ∧ GraphOverPlane G := by
  have hsep : AntilipschitzWith K G := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    exact (hlower.le_mul_dist x y).trans
      (mul_le_mul_of_nonneg_left (project_dist_le _ _) K.coe_nonneg)
  have hproper : IsProperMap G := by
    apply (proper_iff G).mpr
    refine ⟨hG.continuous, fun s hs => ?_⟩
    exact Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨hs.isClosed.preimage hG.continuous, hsep.isBounded_preimage hs.isBounded⟩
  have hclosed := IsClosedEmbedding.of_continuous_injective_isClosedMap hG.continuous
    hsep.injective hproper.isClosedMap
  exact ⟨⟨hG, fderiv_injective_of_separation (hG.differentiable le_rfl) hsep,
    hclosed.isEmbedding, hproper⟩,
    (graphOverPlane_iff_bijective G hsep.injective).mpr ⟨hlower.injective, honto⟩⟩

/-- The abstract step of Proposition 4.1. Choose the tolerance before
fixing L, and the frequency threshold before fixing H. -/
theorem abstractProjectionLemma : AbstractProjectionLemma := by
  rintro B F ⟨hB, R, hleft, hright, K, hK⟩ hF
  let M := K + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (zero_le K) zero_lt_one
  have hR : LipschitzWith M R := hK.weaken le_self_add
  let ε : ℝ≥0 := M⁻¹ / 4
  have hε : 0 < (ε : ℝ) := NNReal.coe_pos.mpr (div_pos (inv_pos.mpr hM) (by norm_num))
  have hsmall : ε + ε < M⁻¹ := by
    have hi : 0 < ((M⁻¹ : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (inv_pos.mpr hM)
    rw [← NNReal.coe_lt_coe, NNReal.coe_add]
    simp only [ε, NNReal.coe_div, NNReal.coe_ofNat]
    linarith
  refine ⟨ε, hε, ?_⟩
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
  exact embedding_graph_of_projection (hFN.add hH.1)
    ((hR.to_rightInverse hleft).add_sub_lipschitzWith herr hsmall)
    (surjective_of_small_error hright hR hM herr hsmall)

end IndependentGraph
