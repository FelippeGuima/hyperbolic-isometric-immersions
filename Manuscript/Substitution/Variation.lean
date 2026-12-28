import Manuscript.Substitution.Mean
import Manuscript.Hamilton.Ball

/-! Continuity, local tame estimates and the directional derivative in
the topology defined by all annular Cᵏ seminorms. -/
noncomputable section
namespace Manuscript.Relative
open Set Filter Topology Hamilton
open scoped ContDiff

variable {a b : ℝ} {ψ : ℝ → ℝ} {hab : a < b}
abbrev scale (h : a < b) := (scalarGrading h).norm

theorem segment_bound (hab : a < b) (k : ℕ) (f g : scalars a b) {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) :
    (scalarGrading hab).norm k (f + s • g) ≤
      (scalarGrading hab).norm k f + (scalarGrading hab).norm k g := by
  refine (map_add_le_add _ _ _).trans (add_le_add le_rfl ?_)
  rw [map_smul_eq_mul,Real.norm_eq_abs,abs_of_nonneg hs.1]
  exact mul_le_of_le_one_left (apply_nonneg _ _) hs.2

theorem local_lipschitz (hψ : ContDiff ℝ ∞ ψ) {m : ℕ}
    (h : ChainBounds (scale hab) m) (f : scalars a b) (n : ℕ) :
    ∃ C > (0:ℝ), ∀ g, (scale hab) (n+m) g ≤ 1 →
      (scale hab) n (liftScalar hψ (f + g) - liftScalar hψ f) ≤ C * (scale hab) n g := by
  have hr : 1 ≤ (scale hab) (n+m) f + 1 := le_add_of_nonneg_left (apply_nonneg _ _)
  obtain ⟨A,hA,hb⟩ := liftScalar_bound hab (scalar_deriv hψ) h hr n
  let C := 2^n * (A * (1 + ((scale hab) (n+m) f + 1)))
  have hc : 0 < C := mul_pos (by positivity) (mul_pos (zero_lt_one.trans_le hA)
    (add_pos zero_lt_one (zero_lt_one.trans_le hr)))
  refine ⟨C,hc,fun g hg => ?_⟩
  rw [← sub_zero (liftScalar hψ _ - _)]
  apply substitution_mean hab hψ n f g 0 (mul_nonneg hc.le (apply_nonneg _ _))
  intro s hs
  rw [sub_zero]
  have hh := (segment_bound hab (n+m) f g hs).trans (add_le_add le_rfl hg)
  refine (product_bound hab _ _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((hb _ (((scalarGrading hab).mono _ (Nat.le_add_left ..)).trans
      hh)).trans ?_) (by positivity)) (apply_nonneg _ _))
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hh) (zero_le_one.trans hA)

local instance (priority := high) scalar_top [uS : UniformSpace ↥(scalars a b)] :
    TopologicalSpace ↥(scalars a b) := uS.toTopologicalSpace

variable [UniformSpace ↥(scalars a b)]

theorem liftScalar_continuous (he : tameSpace.{0,0} (scale hab)) (hψ : ContDiff ℝ ∞ ψ) :
    Continuous (liftScalar (a := a) (b := b) hψ) := by
  obtain ⟨m,h⟩ := he.chainBounds
  have ht := he.2.2.2.2.1
  refine continuous_iff_continuousAt.mpr fun f => (ht.tendsto_nhds _ _).mpr fun n ε hε => ?_
  obtain ⟨C,hC,hb⟩ := local_lipschitz hψ h f n
  filter_upwards [he.ball_mem_nhds f (n+m) zero_lt_one,
    (ht.tendsto_nhds id f).mp tendsto_id n (ε/C) (div_pos hε hC)] with x hx hx'
  have hl := hb (x-f) hx
  rw [add_sub_cancel] at hl
  exact hl.trans_lt ((lt_div_iff₀' hC).mp hx')

theorem liftScalar_tame (he : tameSpace.{0,0} (scale hab)) (hψ : ContDiff ℝ ∞ ψ) :
    tameOn (fun n x => (scale hab) n x) (fun n x => (scale hab) n x) univ (liftScalar hψ) := by
  obtain ⟨m,h⟩ := he.chainBounds
  refine ⟨(liftScalar_continuous he hψ).continuousOn, fun f _ => ?_⟩
  have hr : 1 ≤ (scale hab) m f + 1 := le_add_of_nonneg_left (apply_nonneg _ _)
  refine ⟨{g | (scale hab) m g < (scale hab) m f + 1}, (he.2.2.2.2.1.continuous_seminorm m).continuousAt
    (gt_mem_nhds (lt_add_one _)), subset_univ _,m,0,fun n _ => ?_⟩
  obtain ⟨A,hA,ha⟩ := liftScalar_bound hab hψ h hr n
  exact ⟨A,zero_lt_one.trans_le hA,fun g hg => ha g (le_of_lt hg)⟩

omit [UniformSpace ↥(scalars a b)] in
theorem product_diff (f g w : scalars a b) (t : ℝ) :
    product f (t • w) - t • product g w = t • product (f-g) w := by
  apply scalar_ext
  intro p _
  change f.val p * (t*w.val p) - t * (g.val p * w.val p) =
    t * ((f.val p - g.val p) * w.val p)
  ring

theorem liftScalar_variation (he : tameSpace.{0,0} (scale hab)) (hψ : ContDiff ℝ ∞ ψ)
    (f g : scalars a b) : hasVariation (liftScalar hψ) f g
      (product (liftScalar (scalar_deriv hψ) f) g) := by
  have ht := he.2.2.2.2.1
  haveI := he.2.2.2.1
  haveI := he.2.1
  let L := liftScalar (a := a) (b := b) (scalar_deriv hψ)
  let w := product (L f) g
  refine (ht.tendsto_nhds _ _).mpr fun n ε hε => ?_
  have hlim : Tendsto (fun t : ℝ => L (f + t • g)) (𝓝 0) (𝓝 (L f)) := by
    apply (liftScalar_continuous he (scalar_deriv hψ)).continuousAt.tendsto.comp
    simpa using ((continuous_const (y := f)).add
      (continuous_id.smul (continuous_const (y := g)))).continuousAt (x := (0:ℝ)) |>.tendsto
  let B := 2^n * (scale hab) n g + 1
  have hB : 0 < B := add_pos_of_nonneg_of_pos
    (mul_nonneg (by positivity) (apply_nonneg _ _)) zero_lt_one
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp
    ((ht.tendsto_nhds _ _).mp hlim n (ε/2/B) (div_pos (half_pos hε) hB))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (0:ℝ) hδ)] with t ht' hδ'
  have hne : t ≠ 0 := ht'
  have hb (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      (scale hab) n (product (L (f + s • t • g)) (t • g) - t • w) ≤ ‖t‖ * (ε/2) := by
    unfold w
    rw [product_diff,map_smul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hd' : dist (s*t) 0 < δ := by
      rw [dist_zero_right,norm_mul]
      have hl : ‖s‖ ≤ 1 := by rw [Real.norm_eq_abs,abs_of_nonneg hs.1]; exact hs.2
      exact (mul_le_of_le_one_left (norm_nonneg _) hl).trans_lt
        (by simpa using Metric.mem_ball.mp hδ')
    have h := ((lt_div_iff₀' hB).mp (hd hd')).le
    rw [smul_smul]
    refine (product_bound hab n _ _).trans (le_trans ?_ h)
    unfold B
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (apply_nonneg _ _)
  have hc := substitution_mean hab hψ n f (t • g) (t • w)
    (mul_nonneg (norm_nonneg t) (half_pos hε).le) hb
  change (scale hab) n (t⁻¹ • _ - w) < ε
  rw [← inv_smul_smul₀ hne w ]
  erw [← smul_sub,map_smul_eq_mul,norm_inv]
  exact (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ ‖t‖⁻¹)).trans_lt
    (by rw [inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hne)]; exact half_lt_self hε)

end Manuscript.Relative
