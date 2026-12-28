import Manuscript.Preliminaries.Smooth

/-! Differential converse to tangential compatibility on an open immersed patch in §2. -/

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace HyperbolicPlane.Preliminaries

variable {F V : Surface} {w w' : OneForm} {h Q : Tensor} {p : Plane} {U : Set Plane}

def reconstruct (F : Surface) (w : OneForm) (h : Tensor) : Surface :=
  fun p => lift F p (w p) + normalSolve F p (h p - symNabla F w p)

theorem smooth_reconstruct (hF : ContDiffAt ℝ ∞ F p) (hi : Function.Injective (fderiv ℝ F p))
    (hr : FullRank F p) (hw : ContDiffAt ℝ ∞ w p) (hh : ContDiffAt ℝ ∞ h p) :
    ContDiffAt ℝ ∞ (reconstruct F w h) p :=
  (smooth_lift hF hi hw).add (smooth_normalSolve hF hi hr (hh.sub (smooth_symNabla hF hi hw)))

theorem symNabla_congr (F : Surface) (he : w =ᶠ[𝓝 p] w') :
    symNabla F w p = symNabla F w' p := by
  have hd (j : Fin 2) : (fun q => w q j) =ᶠ[𝓝 p] fun q => w' q j :=
    he.mono fun _ hq => congrFun hq j
  have hn (i j : Fin 2) : nabla F w p i j = nabla F w' p i j := by
    simp only [nabla, partialD, (hd j).fderiv_eq, he.eq_of_nhds]
  simp only [symNabla, hn]

theorem reconstruct_paired (hi : Function.Injective (fderiv ℝ F p)) (hr : FullRank F p)
    (hq : Q p ≠ 0) (hQ : shape F p (Q p) = 0)
    (hc : Compatible F w (h p) (Q p) p) : paired F (reconstruct F w h) p = w p :=
  lower_add_normal hi _ _ (normalSolve_spec hi hr hq hQ
    ((compatible_iff_contract ..).mp hc)).1

theorem reconstruct_variation (hF : ContDiffAt ℝ ∞ F p)
    (hi : Function.Injective (fderiv ℝ F p)) (hr : FullRank F p)
    (hw : ContDiffAt ℝ ∞ w p) (hh : ContDiffAt ℝ ∞ h p)
    (hq : Q p ≠ 0) (hQ : shape F p (Q p) = 0)
    (hc : Compatible F w (h p) (Q p) p)
    (he : paired F (reconstruct F w h) =ᶠ[𝓝 p] w) :
    metricVariation F (reconstruct F w h) p = h p := by
  obtain ⟨hn, hb⟩ := normalSolve_spec hi hr hq hQ ((compatible_iff_contract ..).mp hc)
  rw [normal_metric_variation hF hi ((smooth_reconstruct hF hi hr hw hh).differentiableAt
    (by simp)), symNabla_congr F he, reconstruct, normalPart_add_normal hi _ _ hn, hb,
    add_sub_cancel]

/-- The pairing and the variation force the correction at every point. -/
theorem reconstruct_unique (hF : ContDiffAt ℝ ∞ F p) (hi : Function.Injective (fderiv ℝ F p))
    (hr : FullRank F p) (hV : DifferentiableAt ℝ V p)
    (he : paired F V =ᶠ[𝓝 p] w) (hv : metricVariation F V p = h p) :
    V p = reconstruct F w h p := by
  rw [normal_metric_variation hF hi hV, symNabla_congr F he] at hv
  have hn : normalVariation F p ⟨Gauss.normalPart F p (V p), normalPart_mem hi _⟩ =
      h p - symNabla F w p := eq_sub_iff_add_eq'.mpr hv
  rw [reconstruct, ← hn, normalSolve_left_inverse hr, ← he.eq_of_nhds]
  exact normal_decomposition F p (V p)

/-- On an open patch, the single scalar equation suffices to construct
a smooth field solving all three first-variation equations. No smoothness
assumption on the representative of the annihilator line is needed. -/
theorem reconstruct_on (ho : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    (hi : ∀ p ∈ U, Function.Injective (fderiv ℝ F p))
    (hr : ∀ p ∈ U, FullRank F p) (hw : ContDiffOn ℝ ∞ w U) (hh : ContDiffOn ℝ ∞ h U)
    (hq : ∀ p ∈ U, Q p ≠ 0) (hQ : ∀ p ∈ U, shape F p (Q p) = 0)
    (hc : ∀ p ∈ U, Compatible F w (h p) (Q p) p) :
    ContDiffOn ℝ ∞ (reconstruct F w h) U ∧ EqOn (paired F (reconstruct F w h)) w U ∧
      EqOn (metricVariation F (reconstruct F w h)) h U := by
  have he : EqOn (paired F (reconstruct F w h)) w U :=
    fun p hp => reconstruct_paired (hi p hp) (hr p hp) (hq p hp) (hQ p hp) (hc p hp)
  refine ⟨?_, he, ?_⟩
  · intro p hp
    have hn := ho.mem_nhds hp
    exact (smooth_reconstruct (hF.contDiffAt hn) (hi p hp) (hr p hp) (hw.contDiffAt hn)
      (hh.contDiffAt hn)).contDiffWithinAt
  · intro p hp
    have hn := ho.mem_nhds hp
    exact reconstruct_variation (hF.contDiffAt hn) (hi p hp) (hr p hp) (hw.contDiffAt hn)
      (hh.contDiffAt hn) (hq p hp) (hQ p hp) (hc p hp)
      (eventually_of_mem hn fun _ hq' => he hq')

/-- The full differential equivalence, including uniqueness on the patch. -/
theorem compatibility_on_iff (ho : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    (hi : ∀ p ∈ U, Function.Injective (fderiv ℝ F p))
    (hr : ∀ p ∈ U, FullRank F p) (hw : ContDiffOn ℝ ∞ w U) (hh : ContDiffOn ℝ ∞ h U)
    (hq : ∀ p ∈ U, Q p ≠ 0) (hQ : ∀ p ∈ U, shape F p (Q p) = 0) :
    (∀ p ∈ U, Compatible F w (h p) (Q p) p) ↔
      ∃ V : Surface, ContDiffOn ℝ ∞ V U ∧ EqOn (paired F V) w U ∧ EqOn (metricVariation F V) h U ∧
        ∀ W : Surface, ContDiffOn ℝ ∞ W U → EqOn (paired F W) w U →
          EqOn (metricVariation F W) h U → EqOn W V U := by
  constructor
  · intro hc
    obtain ⟨hs, he, hv⟩ := reconstruct_on ho hF hi hr hw hh hq hQ hc
    refine ⟨_, hs, he, hv, ?_⟩
    intro W hW hWe hWv p hp
    have hn := ho.mem_nhds hp
    exact reconstruct_unique (hF.contDiffAt hn) (hi p hp) (hr p hp)
      ((hW.contDiffAt hn).differentiableAt (by simp))
      (eventually_of_mem hn fun _ hq' => hWe hq') (hWv hp)
  · rintro ⟨V, hV, he, hv, _⟩ p hp
    have hn := ho.mem_nhds hp
    have he' : paired F V =ᶠ[𝓝 p] w := eventually_of_mem hn fun _ hq' => he hq'
    have hc := tangential_compatibility (hF.contDiffAt hn) (hi p hp)
      ((hV.contDiffAt hn).differentiableAt (by simp)) (hQ p hp) _ (hv hp)
    rwa [compatible_iff_contract, symNabla_congr F he', ← compatible_iff_contract] at hc

end HyperbolicPlane.Preliminaries
