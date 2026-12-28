import Manuscript.Join.Convergence

/-! Joint smoothness of the unsheared ribbons in the shape parameter
and the two coordinates. Uniform strict positivity of the angular Jacobian
persists in a neighborhood, even at the endpoints of the parameter interval. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff Real
open HyperbolicSpace.Annulus HyperbolicSpace.Ribbon

namespace Manuscript.Join

variable {v₀ δ l : ℝ}

theorem jac_near (hw : validWidth v₀) (hδ : 0 < δ) (hd : δ < v₀)
    (hl : l ∈ Icc (0:ℝ) (π/2)) :
    ∀ᶠ k in 𝓝 l, ∀ p : Plane, 0 < jac δ k p := by
  let K := Icc (-δ) δ ×ˢ Icc (0:ℝ) (2*π)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  let D := fun q : ℝ × Plane => 1 + q.2.1 * deriv (pitch q.1) q.2.2
  have hc : Continuous D := by
    unfold D
    apply Continuous.add continuous_const
    apply Continuous.mul continuous_snd.fst
    exact (smooth_angle_deriv (f := pitch) contDiff_pitch).continuous.comp
      (f := fun q : ℝ × Plane => (q.1,q.2.2)) (continuous_fst.prodMk continuous_snd.snd)
  have hu : ∀ᶠ k in 𝓝 l, ∀ p ∈ K, 0 < D (k,p) := by
    apply uniform_at_compact hK (fun q => 0 < D q)
    intro p hp
    have hd' : 0 < D (l,p) := hw.2 l hl p.1 ((abs_le.mpr hp.1).trans_lt hd) p.2
    exact (hc.continuousAt (x := (l,p))).eventually (lt_mem_nhds hd')
  filter_upwards [hu] with k hk
  intro p
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos p.2 0
  rw [zero_add] at hm
  have h' := hk (h δ p.1,p.2-m • (2*π))
    ⟨abs_le.mp (h_bound hδ p.1),Ico_subset_Icc_self hm⟩
  change 0 < 1 + h δ p.1 * deriv (pitch k) (p.2-m • (2*π)) at h'
  rw [(deriv_pitch_periodic k).sub_zsmul_eq] at h'
  exact h'

def familyShear (δ : ℝ) (x : ℝ × Plane) := (x.1,shear (theta δ x.1) x.2)
def familyUnshear (δ : ℝ) (x : ℝ × Plane) := (x.1,unshear (theta δ x.1) x.2)

theorem familyShear_smooth (δ : ℝ) : ContDiff ℝ ∞ (familyShear δ) :=
  contDiff_fst.prodMk (contDiff_snd.fst.prodMk (contDiff_theta_family δ))

theorem familyShear_inj (q : Plane) (hj : 0 < jac δ l q) :
    Function.Injective (fderiv ℝ (familyShear δ) (l,q)) := by
  let L := fderiv ℝ (familyShear δ) (l,q)
  have hL : HasFDerivAt (familyShear δ) L (l,q) :=
    ((familyShear_smooth δ).differentiable (by simp) (l,q)).hasFDerivAt
  have h₁ (v : ℝ × Plane) : (L v).1 = v.1 :=
    DFunLike.congr_fun (hL.fst.unique hasFDerivAt_fst) v
  have h₂ (v : Plane) :
      (L (0,v)).2 = fderiv ℝ (shear (theta δ l)) q v := by
    have he := (hL.snd.comp q
      ((hasFDerivAt_const l q (𝕜 := ℝ)).prodMk (hasFDerivAt_id q))).fderiv
    exact DFunLike.congr_fun he.symm v
  intro v w e
  have he : L (v-w) = 0 := by rw [map_sub,show L v = L w from e,sub_self]
  have hf : (v-w).1 = 0 := by rw [← h₁,he]; rfl
  apply sub_eq_zero.mp
  refine Prod.ext hf ?_
  apply fderiv_shear_injective (contDiff_theta δ l) (p := q)
    (by rw [da_theta]; exact hj.ne')
  rw [← h₂,show (0,(v-w).2) = v-w from Prod.ext hf.symm rfl,he]
  change (0 : Plane) = fderiv ℝ (shear (theta δ l)) q 0
  rw [map_zero]

theorem unshear_smooth_at (hj : ∀ᶠ k in 𝓝 l, ∀ p, 0 < jac δ k p) (p : Plane) :
    ContDiffAt ℝ ∞ (familyUnshear δ) (l,p) := by
  obtain ⟨q,rfl⟩ := (shearBijective hj.self_of_nhds).2 p
  change ContDiffAt ℝ ∞ (familyUnshear δ) (familyShear δ (l,q))
  have hs : ContDiffAt ℝ ∞ (familyShear δ) (l,q) := (familyShear_smooth δ).contDiffAt
  let L := (fderiv ℝ (familyShear δ) (l,q)).toLinearMap
  have hi : Function.Injective L := familyShear_inj q (hj.self_of_nhds q)
  let e : (ℝ × Plane) ≃L[ℝ] (ℝ × Plane) :=
    (LinearEquiv.ofBijective L ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  have hd : HasFDerivAt (familyShear δ) (e : (ℝ × Plane) →L[ℝ] (ℝ × Plane)) (l,q) :=
    (hs.differentiableAt (by simp)).hasFDerivAt
  have hn : 1 ≤ (∞ : WithTop ℕ∞) := by simp
  apply (hs.to_localInverse hd hn).congr_of_eventuallyEq
  apply (hs.hasStrictFDerivAt' hd hn).localInverse_unique (g := familyUnshear δ)
  filter_upwards [continuousAt_fst.eventually hj] with y hy
  exact Prod.ext rfl (Function.leftInverse_invFun (shearBijective hy).1 y.2)

theorem bent_uncurry (δ : ℝ) : Function.uncurry (bent δ) =
    (fun x : ℝ × Plane => reference δ x.1 x.2) ∘ familyUnshear δ := by
  funext x
  simp only [Function.uncurry, Function.comp_apply, familyUnshear, bent]

theorem bent_smooth_at (hj : ∀ᶠ k in 𝓝 l, ∀ p, 0 < jac δ k p) (p : Plane) :
    ContDiffAt ℝ ∞ (Function.uncurry (bent δ)) (l,p) :=
  by
    rw [bent_uncurry]
    exact (contDiff_reference_family δ).contDiffAt.comp _ (unshear_smooth_at hj p)

end Manuscript.Join
