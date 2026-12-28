import Manuscript.Hamilton.Calculus.Basic
import Manuscript.Hamilton.TaylorScalar

/-! A chain rule for jointly continuous directional derivatives on graded spaces. -/

noncomputable section
open Set Filter Topology
namespace Manuscript.Hamilton

universe u v w
variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  {F : Type v} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  {G : Type w} [AddCommGroup G] [Module ℝ G]

structure DerivativeOn (U : Set E) (f : E → F) (D : E × E → F) : Prop where
  isOpen : IsOpen U
  deriv : ∀ x ∈ U, ∀ h, hasVariation f x h (D (x,h))
  continuous : ContinuousOn D (U ×ˢ univ)

variable {U : Set E} {f : E → F} {D : E × E → F} {x h : E} {v : F}

section
omit [TopologicalSpace E]

theorem hasVariation.unique [T2Space F] (h₁ : hasVariation f x h v) {v' : F}
    (h₂ : hasVariation f x h v') : v = v' := tendsto_nhds_unique h₁ h₂

theorem hasVariation.add [ContinuousAdd F] {g : E → F} {u : F}
    (h₁ : hasVariation f x h v) (h₂ : hasVariation g x h u) :
    hasVariation (fun y => f y + g y) x h (v + u) := by
  unfold hasVariation at *
  simpa only [add_sub_add_comm, smul_add] using h₁.add h₂

theorem hasVariation.prodMk [TopologicalSpace G] {g : E → G} {u : G}
    (h₁ : hasVariation f x h v) (h₂ : hasVariation g x h u) :
    hasVariation (fun y => (f y,g y)) x h (v,u) := by
  unfold hasVariation at *
  exact h₁.prodMk_nhds h₂

theorem hasVariation_const (x h : E) (c : F) : hasVariation (fun _ => c) x h 0 := by
  simp [hasVariation]
  exact tendsto_const_nhds

theorem hasVariation_linear (L : E →ₗ[ℝ] F) (x h : E) : hasVariation L x h (L h) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : t ≠ 0 := ht
  simp [inv_smul_smul₀ hn]

theorem hasVariation_sum [ContinuousAdd F] {ι : Type*} (s : Finset ι)
    {a : ι → E → F} {b : ι → F} (ha : ∀ i, hasVariation (a i) x h (b i)) :
    hasVariation (fun y => ∑ i ∈ s, a i y) x h (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasVariation_const x h (0:F)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (ha i).add ih

end

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

theorem hasVariation.congr {g : E → F} (hf : hasVariation f x h v) (he : g =ᶠ[𝓝 x] f) :
    hasVariation g x h v := by
  have hc : Tendsto (fun t : ℝ => x + t • h) (𝓝[≠] 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x + t • h) by fun_prop).continuousWithinAt
      (x := (0:ℝ)) (s := {0}ᶜ) |>.tendsto
  unfold hasVariation at *
  apply hf.congr'
  filter_upwards [hc.eventually he] with t ht
  rw [ht, he.eq_of_nhds]

private theorem segment_eventually {y k : ℝ → E}
    (hy : Tendsto y (𝓝[≠] 0) (𝓝 x)) (hk : Tendsto k (𝓝[≠] 0) (𝓝 h))
    {P : E × E → Prop} (hp : ∀ᶠ z in 𝓝 (x,h), P z) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ a ∈ Icc (0:ℝ) 1, P (y t + (a*t) • k t, k t) := by
  let g (z : ℝ × E × E) := (z.2.1 + z.1 • z.2.2, z.2.2)
  have hc : Continuous g := by unfold g; fun_prop
  have he : ∀ᶠ z in 𝓝 ((0:ℝ), x, h), P (g z) :=
    hc.continuousAt.eventually (by simpa [g] using hp)
  obtain ⟨S, hs, T, ht, hst⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp hs
  have hsmall : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t| < δ := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℝ) hδ)] with t ht
    simpa [Metric.mem_ball, Real.dist_eq] using ht
  filter_upwards [hsmall, (hy.prodMk_nhds hk).eventually ht] with t hsmall' hmem
  intro a ha
  have hm : a*t ∈ S := by
    apply hd
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg ha.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha.2).trans_lt hsmall'
  exact hst (show (a*t,y t,k t) ∈ S ×ˢ T from ⟨hm,hmem⟩)

variable [IsTopologicalAddGroup F] {s : ℕ → Seminorm ℝ F}

/-- The difference quotient still converges when the base and direction
vary with the step parameter. A supporting functional realizes the seminorm
of each error, reducing the estimate to one real mean value. -/
theorem DerivativeOn.moving (d : DerivativeOn U f D) (hs : WithSeminorms s)
    (hx : x ∈ U) {y k : ℝ → E}
    (hy : Tendsto y (𝓝[≠] 0) (𝓝 x)) (hk : Tendsto k (𝓝[≠] 0) (𝓝 h)) :
    Tendsto (fun t : ℝ => t⁻¹ • (f (y t + t • k t) - f (y t))) (𝓝[≠] 0) (𝓝 (D (x,h))) := by
  rw [hs.tendsto_nhds]
  intro n ε hε
  have hN : U ×ˢ (univ : Set E) ∈ 𝓝 (x,h) := prod_mem_nhds (d.isOpen.mem_nhds hx) univ_mem
  have hc := d.continuous.continuousAt hN
  have he := (hs.tendsto_nhds _ _).mp hc.tendsto n ε hε
  filter_upwards [segment_eventually hy hk (Eventually.and (show ∀ᶠ z in 𝓝 (x,h),
    z.1 ∈ U from (show ∀ᶠ z in 𝓝 (x,h), z ∈ U ×ˢ univ from hN).mono (fun _ h => h.1)) he), self_mem_nhdsWithin] with t hseg ht
  have hne : t ≠ 0 := ht
  obtain ⟨L, hL, hbound⟩ := Taylor.support (s n) (hs.continuous_seminorm n)
    (t⁻¹ • (f (y t + t • k t) - f (y t)) - D (x,h))
  let c (a : ℝ) := L (f (y t + (a*t) • k t))
  let dc (a : ℝ) := L (D (y t + (a*t) • k t, k t)) * t
  have hc' (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) : HasDerivAt c (dc a) a := by
    have hd := Taylor.line_derivative L (a*t) (d.deriv _ (hseg a ha).1 (k t))
    simpa only [one_mul] using hd.comp a ((hasDerivAt_id' a).mul_const t)
  obtain ⟨a, ha, ha'⟩ := exists_hasDerivAt_eq_slope c dc zero_lt_one
    (fun a ha => (hc' a ha).continuousAt.continuousWithinAt)
    (fun a ha => hc' a (Ioo_subset_Icc_self ha))
  simp only [dc, c, zero_mul, one_mul, zero_smul, add_zero, sub_zero, div_one] at ha'
  rw [← hL, map_sub, map_smul, map_sub, smul_eq_mul, ← ha', mul_comm _ t,
    inv_mul_cancel_left₀ hne, ← map_sub]
  exact (le_abs_self _).trans_lt ((hbound _).trans_lt (hseg a (Ioo_subset_Icc_self ha)).2)

theorem DerivativeOn.chain (d : DerivativeOn U f D) (hs : WithSeminorms s)
    {a b : G} {g : G → E} (hx : g a ∈ U) (hg : hasVariation g a b h) :
    hasVariation (fun z => f (g z)) a b (D (g a, h)) := by
  apply (d.moving hs hx tendsto_const_nhds hg).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : t ≠ 0 := ht
  simp [smul_inv_smul₀ hn]

theorem DerivativeOn.add [T2Space F] (d : DerivativeOn U f D) (hs : WithSeminorms s)
    (hx : x ∈ U) (a b : E) : D (x,a+b) = D (x,a) + D (x,b) := by
  have hb : Tendsto (fun t : ℝ => x + t • a) (𝓝[≠] 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x + t • a) by fun_prop).continuousWithinAt
      (x := (0:ℝ)) (s := {0}ᶜ) |>.tendsto
  have h₁ := d.deriv x hx a
  unfold hasVariation at h₁
  have h₂ := d.moving hs hx hb (tendsto_const_nhds (x := b))
  apply (d.deriv x hx (a+b)).unique
  apply (h₁.add h₂).congr'
  filter_upwards with t
  rw [smul_add t a b, ← add_assoc x, ← smul_add, add_comm (_ - _), sub_add_sub_cancel]

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [IsTopologicalAddGroup F] in
theorem DerivativeOn.smul [T2Space F] [ContinuousSMul ℝ F] (d : DerivativeOn U f D)
    (hx : x ∈ U) (a : E) (c : ℝ) : D (x,c • a) = c • D (x,a) := by
  by_cases hc : c = 0
  · rw [hc, zero_smul, zero_smul]
    exact (d.deriv x hx 0).unique (by simp [hasVariation])
  have ht : Tendsto (fun t : ℝ => t*c) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using (show Continuous (fun t : ℝ => t*c) by fun_prop).continuousWithinAt
        (x := (0:ℝ)) (s := {0}ᶜ) |>.tendsto
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_ne_zero ht hc
  have ha := d.deriv x hx a
  unfold hasVariation at ha
  apply (d.deriv x hx (c • a)).unique
  apply ((tendsto_const_nhds (x := c)).smul (ha.comp ht)).congr'
  filter_upwards with t
  simp only [Function.comp_def, mul_inv_rev, mul_smul, smul_inv_smul₀ hc]

end Manuscript.Hamilton
