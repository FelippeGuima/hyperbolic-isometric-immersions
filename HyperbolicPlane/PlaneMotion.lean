import HyperbolicSpace.Definitions

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! Moving a realization from the standard coordinate plane to any affine two-plane. -/
noncomputable section
namespace HyperbolicPlane

theorem horizontal_rank : Module.finrank ℝ (LinearMap.range horizontal) = 2 := by
  have hinj : Function.Injective horizontal := by
    intro x y h
    exact Prod.ext (congrArg (fun z : Ambient => z 0) h) (congrArg (fun z : Ambient => z 1) h)
  rw [LinearMap.finrank_range_of_inj hinj]
  simp [Plane]

theorem horizontal_dist (x : Ambient) {δ : ℝ} (h₂ : |x 2| < δ / 2) (h₃ : |x 3| < δ / 2) :
    dist x (horizontal (x 0, x 1)) < δ := by
  have hd : 0 < δ := by linarith [abs_nonneg (x 2)]
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sqrt_lt (by positivity) hd.le]
  simp [horizontal, Fin.sum_univ_four, Real.norm_eq_abs]
  nlinarith [sq_lt_sq' (abs_lt.mp h₂).1 (abs_lt.mp h₂).2,
    sq_lt_sq' (abs_lt.mp h₃).1 (abs_lt.mp h₃).2]

theorem affine_plane_motion (E : AffineSubspace ℝ Ambient)
    (hd : Module.finrank ℝ E.direction = 2) :
    ∃ (Q : Ambient ≃ₗᵢ[ℝ] Ambient) (b : Ambient), ∀ z, Q (horizontal z) + b ∈ E := by
  obtain ⟨b, hb⟩ := E.nonempty_iff_ne_bot.mpr (by
    intro h
    rw [h, AffineSubspace.direction_bot, finrank_bot] at hd
    contradiction)
  let V := LinearMap.range horizontal
  let L : V ≃ₗᵢ[ℝ] E.direction := (stdOrthonormalBasis ℝ V).repr.trans
    ((stdOrthonormalBasis ℝ E.direction).reindex (finCongr (hd.trans horizontal_rank.symm))).repr.symm
  let J : V →ₗᵢ[ℝ] Ambient := E.direction.subtypeₗᵢ.comp L.toLinearIsometry
  refine ⟨J.extend.toLinearIsometryEquiv rfl, b, fun z => ?_⟩
  let w : V := ⟨horizontal z, z, rfl⟩
  change J.extend (w : Ambient) + b ∈ E
  rw [J.extend_apply w]
  exact AffineSubspace.vadd_mem_of_mem_direction (L w).property hb

theorem RealizesPlane.move {F : Surface} (hf : RealizesPlane F)
    (Q : Ambient ≃ₗᵢ[ℝ] Ambient) (b : Ambient) : RealizesPlane (fun p => Q (F p) + b) := by
  obtain ⟨ha, he, hp, hg⟩ := hf
  let M := (Q.toIsometryEquiv.trans (IsometryEquiv.addRight b)).toHomeomorph
  let D := Q.toLinearIsometry.toContinuousLinearMap
  refine ⟨fun p => ((D.analyticAt _).comp (ha p)).add analyticAt_const,
    M.isEmbedding.comp he, M.isProperMap.comp hp, fun p v w => ?_⟩
  have h := (D.hasFDerivAt.comp p (ha p).differentiableAt.hasFDerivAt).add_const b
  change HasFDerivAt (fun p => Q (F p) + b) _ p at h
  rw [h.fderiv]
  exact (Q.inner_map_map _ _).trans (hg p v w)

/-- A coordinate estimate suffices for a tube of any position and orientation. -/
theorem tube_of_coordinates (E : AffineSubspace ℝ Ambient)
    (hd : Module.finrank ℝ E.direction = 2) {δ : ℝ} {F : Surface} (hf : RealizesPlane F)
    (hc : ∀ p, |F p 2| < δ / 2 ∧ |F p 3| < δ / 2) :
    ∃ G, RealizesPlane G ∧ InTube E δ G := by
  obtain ⟨Q, b, hQ⟩ := affine_plane_motion E hd
  refine ⟨_, hf.move Q b, fun p => ⟨_, hQ (F p 0, F p 1), ?_⟩⟩
  rw [dist_add_right, Q.isometry.dist_eq]
  exact horizontal_dist _ (hc p).1 (hc p).2

end HyperbolicPlane
