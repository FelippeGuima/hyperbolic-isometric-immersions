import Manuscript.Annulus.Warped

/-! The special metrics used in §11 converge to the constant metric in
every fixed finite order on the closed interval of Proposition 10.3. -/
noncomputable section
open Set Filter
open scoped ContDiff Topology
open HyperbolicSpace.Annulus

namespace Manuscript.Annular

/-- The derivative in the radial variable remains smooth as a function
of both the parameter and radial variable. -/
private theorem slice_smooth (j : ℕ) (f : Plane → ℝ) (p : Plane)
    (h : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ f y) :
    ContDiffAt ℝ ∞ (fun y : Plane => iteratedDeriv j (fun t => f (y.1,t)) y.2) p := by
  induction j generalizing p with
  | zero => simpa using h.self_of_nhds
  | succ j ih =>
    let g := fun y : Plane => iteratedDeriv j (fun t => f (y.1,t)) y.2
    have hg : ContDiffAt ℝ ∞ g p := ih p h
    have hs : ContDiffAt ℝ ∞ (fun y => fderiv ℝ g y (0,1)) p :=
      (hg.fderiv_right (by simp)).clm_apply contDiffAt_const
    apply hs.congr_of_eventuallyEq
    filter_upwards [h.eventually_nhds] with y hy
    rw [iteratedDeriv_succ]
    have hd := ((ih y hy).differentiableAt (by simp)).hasFDerivAt
    exact (hd.comp_hasDerivAt y.2 ((hasDerivAt_const y.2 y.1).prodMk (hasDerivAt_id y.2))).deriv

private theorem uniform_on_interval (U : ℝ) (P : Plane → Prop)
    (h : ∀ u ∈ Icc 0 U, ∀ᶠ p in 𝓝 ((0:ℝ),u), P p) :
    ∀ᶠ ε : ℝ in 𝓝 0, ∀ u ∈ Icc 0 U, P (ε,u) := by
  have ht : ∀ᶠ p in 𝓝ˢ (({0} : Set ℝ) ×ˢ Icc 0 U), P p := by
    rw [eventually_nhdsSet_iff_forall]
    rintro ⟨a,u⟩ ⟨ha,hu⟩
    have : a = 0 := ha
    subst a
    exact h u hu
  rw [isCompact_singleton.nhdsSet_prod_eq isCompact_Icc,nhdsSet_singleton] at ht
  obtain ⟨A,hA,K,hK,hAK⟩ := Filter.mem_prod_iff.mp ht
  filter_upwards [hA] with ε hε
  intro u hu
  exact hAK (show (ε,u) ∈ A ×ˢ K from ⟨hε,subset_of_mem_nhdsSet hK hu⟩)

/-- The zeroth order is included, so the hypotheses also give strict
positivity when the tolerance is at most 1/2. -/
theorem nearOne_of_family {U τ : ℝ} (hU : 0 < U) (N : ℕ) (hτ : 0 < τ) (f : Plane → ℝ)
    (hs : ∀ u ∈ Icc 0 U, ∀ᶠ p in 𝓝 ((0:ℝ),u), ContDiffAt ℝ ∞ f p)
    (hz : ∀ u, f (0,u) = 1) :
    ∀ᶠ ε : ℝ in 𝓝 0, nearOne U N τ (fun u => f (ε,u)) := by
  have hc (j : ℕ) : ∀ᶠ ε : ℝ in 𝓝 0, ∀ u ∈ Icc 0 U,
      ‖iteratedDeriv j (fun t => f (ε,t)-1) u‖ < τ := by
    apply uniform_on_interval U (fun y => ‖iteratedDeriv j (fun t => f (y.1,t)-1) y.2‖ < τ)
    intro u hu
    have hd := (slice_smooth j (fun y => f y - 1) (0,u)
      ((hs u hu).mono (fun _ hx => hx.sub contDiffAt_const))).continuousAt.norm
    have he : iteratedDeriv j (fun t => f (0,t)-1) u = 0 := by
      suffices iteratedDeriv j (fun _ : ℝ => (0:ℝ)) = 0 by simp [hz,this]
      clear hd
      induction j with
      | zero => rfl
      | succ j ih => rw [iteratedDeriv_succ,ih]; simp
    exact hd.eventually (gt_mem_nhds (by simpa only [he, norm_zero] using hτ))
  have hd := uniform_on_interval U (fun p => ContDiffAt ℝ ∞ f p) hs
  filter_upwards [hd,(eventually_all_finset (Finset.range (N+1))).mpr (fun j _ => hc j)]
    with ε hε hbound
  have hslice (u : ℝ) (hu : u ∈ Icc 0 U) :
      ContDiffAt ℝ ∞ (fun t => f (ε,t)) u :=
    (hε u hu).comp u (contDiffAt_const.prodMk contDiffAt_id)
  refine ⟨fun u hu => (hslice u hu).contDiffWithinAt, fun j hj u hu => ?_⟩
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hU)
    (contDiffAt_infty.mp ((hslice u hu).sub contDiffAt_const) j) hu]
  exact hbound j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) u hu

def radialWeight (B ε u : ℝ) := Real.sqrt (1 - B * ε^2 * Real.exp (2*ε*u))
def angularWeight (ε u : ℝ) := Real.exp (ε*u)

theorem exponential_near (B : ℝ) {U τ : ℝ} (hU : 0 < U) (N : ℕ) (hτ : 0 < τ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, nearOne U N τ (radialWeight B ε) ∧
      nearOne U N τ (angularWeight ε) := by
  have hr : ∀ᶠ ε : ℝ in 𝓝 0, nearOne U N τ (radialWeight B ε) := by
    apply nearOne_of_family hU N hτ (fun y => radialWeight B y.1 y.2)
    · intro u _
      let r := fun y : Plane => 1 - B * y.1^2 * Real.exp (2*y.1*y.2)
      have ht : ContDiff ℝ ∞ r := by unfold r; fun_prop
      filter_upwards [ht.continuous.continuousAt.eventually
        (lt_mem_nhds (by simp [r] : 0 < r (0,u)))] with y hy
      exact ht.contDiffAt.sqrt (ne_of_gt hy)
    · simp [radialWeight]
  have hw : ∀ᶠ ε : ℝ in 𝓝 0, nearOne U N τ (angularWeight ε) := by
    apply nearOne_of_family hU N hτ (fun y => angularWeight y.1 y.2)
    · exact fun _ _ => Eventually.of_forall fun _ => by unfold angularWeight; fun_prop
    · simp [angularWeight]
  exact (hr.and hw).filter_mono nhdsWithin_le_nhds

theorem exponential_warp (H : Proposition103) (B : ℝ) :
    ∃ U > (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ G,
      warpedJoin U (radialWeight B ε) (angularWeight ε) G := by
  obtain ⟨U,hU,N,_,τ,hτ,_,h⟩ := H
  refine ⟨U,hU,?_⟩
  filter_upwards [exponential_near B hU N hτ] with ε hε
  obtain ⟨G,hG,_⟩ := h _ _ hε.1 hε.2
  exact ⟨G,hG⟩

end Manuscript.Annular
