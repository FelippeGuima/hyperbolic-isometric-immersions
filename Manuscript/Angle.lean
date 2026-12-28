import Manuscript.RibbonStatement

/-! The angular lift has a smooth inverse for every width allowed in §9. -/
noncomputable section
open scoped ContDiff Real
open HyperbolicSpace.Annulus HyperbolicSpace.Ribbon
namespace Manuscript

theorem validWidth_exists : ∃ v₀, validWidth v₀ := by
  obtain ⟨v₀, h, hD⟩ := exists_uniform_radius
  exact ⟨v₀, h, fun l hl v hv t => lt_of_lt_of_le (by norm_num) (hD l hl t v hv.le)⟩

theorem angularBijective (l v : ℝ) (hD : ∀ t, 0 < 1 + v * deriv (pitch l) t) :
    Function.Bijective (fun t => t + v * pitch l t) := by
  let f := fun t => t + v * pitch l t
  have hd : ∀ t, HasDerivAt f (1 + v * deriv (pitch l) t) t := fun t =>
    (hasDerivAt_id' t).add ((hasDerivAt_pitch l t).const_mul v)
  refine ⟨(strictMono_of_hasDerivAt_pos hd hD).injective, ?_⟩
  have hper : Function.Periodic (fun t => v * pitch l t) (2 * π) :=
    fun t => congrArg (v * ·) (pitch_periodic l t)
  have hc : Continuous (fun t => v * pitch l t) := continuous_const.mul
    (smooth_slice (f := pitch) contDiff_pitch l).continuous
  obtain ⟨M,hM⟩ := (hper.isBounded_of_continuous (by positivity) hc).exists_norm_le
  have hm (x : ℝ) : |v * pitch l x| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact hM _ ⟨x,rfl⟩
  have hM₀ := (abs_nonneg _).trans (hm 0)
  intro y
  have hmem : y ∈ Set.Icc (f (y-M)) (f (y+M)) := by
    constructor
    · dsimp [f]; linarith [(abs_le.mp (hm (y-M))).2]
    · dsimp [f]; linarith [(abs_le.mp (hm (y+M))).1]
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (by linarith : y-M ≤ y+M) hfc.continuousOn hmem
  exact ⟨x,hx⟩

variable {δ l : ℝ}

theorem shearBijective (hD : ∀ p, 0 < jac δ l p) :
    Function.Bijective (shear (theta δ l)) := by
  have hb (u : ℝ) := angularBijective l (h δ u) (fun t => hD (u,t))
  constructor
  · rintro ⟨u,t⟩ ⟨u',t'⟩ he
    obtain ⟨rfl, ht⟩ := Prod.mk.inj he
    exact Prod.ext rfl ((hb u).1 ht)
  · rintro ⟨u,t⟩
    obtain ⟨s, hs⟩ := (hb u).2 t
    exact ⟨(u,s), Prod.ext rfl hs⟩

theorem jac_pos {v₀ : ℝ} (hw : validWidth v₀) (hδ : 0 < δ) (hsmall : δ < v₀)
    (hl : l ∈ Set.Icc (0 : ℝ) (π / 2)) (p : Plane) : 0 < jac δ l p :=
  hw.2 l hl _ ((h_bound hδ p.1).trans_lt hsmall) p.2

theorem bent_shear (hD : ∀ p, 0 < jac δ l p) (p : Plane) :
    bent δ l (shear (theta δ l) p) = reference δ l p := by
  unfold bent unshear
  rw [Function.comp_apply, Function.leftInverse_invFun (shearBijective hD).1 p]

theorem bent_smooth (hD : ∀ p, 0 < jac δ l p) :
    ContDiff ℝ ∞ (bent δ l) := by
  refine (contDiff_reference δ l).comp ?_
  apply contDiff_iff_contDiffAt.mpr
  intro p
  obtain ⟨q,rfl⟩ := (shearBijective hD).2 p
  have hs : ContDiffAt ℝ ∞ (shear (theta δ l)) q :=
    (contDiff_shear (contDiff_theta δ l)).contDiffAt
  let L := (fderiv ℝ (shear (theta δ l)) q).toLinearMap
  have hi : Function.Injective L :=
    fderiv_shear_injective (contDiff_theta δ l) (by rw [da_theta]; exact (hD q).ne')
  let e : Plane ≃L[ℝ] Plane :=
    (LinearEquiv.ofBijective L ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  have hd : HasFDerivAt (shear (theta δ l)) (e : Plane →L[ℝ] Plane) q :=
    (hs.differentiableAt (by simp)).hasFDerivAt
  have hn : 1 ≤ (∞ : WithTop ℕ∞) := by simp
  apply (hs.to_localInverse hd hn).congr_of_eventuallyEq
  exact (hs.hasStrictFDerivAt' hd hn).localInverse_unique (g := unshear (theta δ l))
    (Filter.Eventually.of_forall (Function.leftInverse_invFun (shearBijective hD).1))

end Manuscript
