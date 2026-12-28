import Mathlib

/-! Convergence of all jets of a family, allowing the evaluation point to
move. The composition rule follows from the finite Faà di Bruno sums.
Uniformity on each compact set follows by a finite cover. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Manuscript.Prescribe

variable {ι : Type} {L : Filter ι}
variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem uniform_compact {X : Type} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    (P : ι × X → Prop) (h : ∀ x ∈ K, ∀ᶠ q in L ×ˢ 𝓝 x, P q) :
    ∀ᶠ t in L, ∀ x ∈ K, P (t,x) := by
  have h' : ∀ᶠ q in L ×ˢ 𝓝ˢ K, P q := hK.mem_prod_nhdsSet_of_forall h
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_prod_iff.mp h'
  filter_upwards [hA] with t ht
  exact fun x hx => hAB (show (t,x) ∈ A ×ˢ B from ⟨ht,subset_of_mem_nhdsSet hB hx⟩)

structure JetLimit (L : Filter ι) (f : ι → E → F) (g : E → F) : Prop where
  smooth : ∀ᶠ t in L, ContDiff ℝ ∞ (f t)
  limitSmooth : ContDiff ℝ ∞ g
  jet : ∀ (n : ℕ) (x : E), Tendsto (fun q : ι × E => iteratedFDeriv ℝ n (f q.1) q.2)
    (L ×ˢ 𝓝 x) (𝓝 (iteratedFDeriv ℝ n g x))

namespace JetLimit
variable {f g : ι → E → F} {f₀ g₀ : E → F}

theorem value (hf : JetLimit L f f₀) (x : E) :
    Tendsto (fun q : ι × E => f q.1 q.2) (L ×ˢ 𝓝 x) (𝓝 (f₀ x)) := by
  have h := (continuousMultilinearCurryFin0 ℝ E F).continuous.continuousAt.tendsto.comp
    (hf.jet 0 x)
  simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_def,
    LinearIsometryEquiv.apply_symm_apply] using h

theorem fixed (L : Filter ι) (hf : ContDiff ℝ ∞ f₀) : JetLimit L (fun _ => f₀) f₀ :=
  ⟨Eventually.of_forall fun _ => hf, hf, fun _ _ =>
    (hf.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).continuousAt.tendsto.comp
      tendsto_snd⟩

theorem congr (hf : JetLimit L f f₀) (he : f =ᶠ[L] g) (h₀ : f₀ = g₀) :
    JetLimit L g g₀ := by
  subst g₀
  refine ⟨(hf.smooth.and he).mono fun _ h => h.2 ▸ h.1, hf.limitSmooth, fun n x => (hf.jet n x).congr' ?_⟩
  filter_upwards [tendsto_fst.eventually he] with q hq
  exact congrArg (fun F => iteratedFDeriv ℝ n F q.2) hq

theorem add (hf : JetLimit L f f₀) (hg : JetLimit L g g₀) :
    JetLimit L (fun t x => f t x + g t x) (fun x => f₀ x + g₀ x) := by
  refine ⟨(hf.smooth.and hg.smooth).mono fun _ h => h.1.add h.2,
    hf.limitSmooth.add hg.limitSmooth,fun n x => ?_⟩
  rw [iteratedFDeriv_add_apply' (contDiffAt_infty.mp hf.limitSmooth.contDiffAt n)
    (contDiffAt_infty.mp hg.limitSmooth.contDiffAt n)]
  apply ((hf.jet n x).add (hg.jet n x)).congr'
  filter_upwards [tendsto_fst.eventually hf.smooth,tendsto_fst.eventually hg.smooth] with q h k
  exact (iteratedFDeriv_add_apply' (contDiffAt_infty.mp h.contDiffAt n)
    (contDiffAt_infty.mp k.contDiffAt n)).symm

theorem comp {u : ι → F → G} {u₀ : F → G} (hu : JetLimit L u u₀)
    (hf : JetLimit L f f₀) : JetLimit L (fun t => u t ∘ f t) (u₀ ∘ f₀) := by
  refine ⟨(hu.smooth.and hf.smooth).mono fun _ h => h.1.comp h.2,
    hu.limitSmooth.comp hf.limitSmooth,fun n x => ?_⟩
  have ht : Tendsto (fun q : ι × E => (q.1,f q.1 q.2)) (L ×ˢ 𝓝 x)
      (L ×ˢ 𝓝 (f₀ x)) := tendsto_fst.prodMk (hf.value x)
  have hn : (n : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  rw [iteratedFDeriv_comp hu.limitSmooth.contDiffAt hf.limitSmooth.contDiffAt hn]
  suffices Tendsto (fun q : ι × E =>
      (ftaylorSeries ℝ (u q.1) (f q.1 q.2)).taylorComp (ftaylorSeries ℝ (f q.1) q.2) n)
      (L ×ˢ 𝓝 x) (𝓝 ((ftaylorSeries ℝ u₀ (f₀ x)).taylorComp (ftaylorSeries ℝ f₀ x) n)) by
    apply this.congr'
    filter_upwards [tendsto_fst.eventually hu.smooth,tendsto_fst.eventually hf.smooth]
      with q h k
    exact (iteratedFDeriv_comp h.contDiffAt k.contDiffAt hn).symm
  apply tendsto_finset_sum
  intro c _
  let B := c.compAlongOrderedFinpartitionL ℝ E F G
  have hB := (B.analyticOnNhd_uncurry_of_multilinear _ (mem_univ
    (iteratedFDeriv ℝ c.length u₀ (f₀ x), fun i => iteratedFDeriv ℝ (c.partSize i) f₀ x)))
    |>.continuousAt
  exact hB.tendsto.comp (((hu.jet c.length _).comp ht).prodMk_nhds
    (tendsto_pi_nhds.mpr (fun i => hf.jet (c.partSize i) x)))

theorem post (hf : JetLimit L f f₀) {u : F → G} (hu : ContDiff ℝ ∞ u) :
    JetLimit L (fun t x => u (f t x)) (fun x => u (f₀ x)) :=
  (fixed L hu).comp hf

theorem pair (hf : JetLimit L f f₀) {u : ι → E → G} {u₀ : E → G} (hu : JetLimit L u u₀) :
    JetLimit L (fun t x => (f t x,u t x)) (fun x => (f₀ x,u₀ x)) := by
  have h := (hf.post (ContinuousLinearMap.inl ℝ F G).contDiff).add
    (hu.post (ContinuousLinearMap.inr ℝ F G).contDiff)
  simpa [ContinuousLinearMap.inl_apply,ContinuousLinearMap.inr_apply] using h

theorem derivMap (hf : JetLimit L f f₀) :
    JetLimit L (fun t => fderiv ℝ (f t)) (fderiv ℝ f₀) := by
  refine ⟨hf.smooth.mono fun _ h => h.fderiv_right (by simp),
    hf.limitSmooth.fderiv_right (by simp),fun n x => ?_⟩
  have h := (continuousMultilinearCurryRightEquiv' ℝ n E F).continuous.continuousAt.tendsto.comp
    (hf.jet (n+1) x)
  simpa only [Function.comp_def, iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,
    LinearIsometryEquiv.apply_symm_apply] using h

theorem uniform {K : Set E} (hf : JetLimit L f f₀) (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ∀ᶠ t in L, ∀ x ∈ K, ‖iteratedFDeriv ℝ n (f t) x - iteratedFDeriv ℝ n f₀ x‖ < ε := by
  apply uniform_compact hK (fun q =>
    ‖iteratedFDeriv ℝ n (f q.1) q.2 - iteratedFDeriv ℝ n f₀ q.2‖ < ε)
  intro x _
  exact ((hf.jet n x).sub ((fixed L hf.limitSmooth).jet n x)).norm.eventually
    (gt_mem_nhds (by simpa using hε))

end JetLimit
end Manuscript.Prescribe
