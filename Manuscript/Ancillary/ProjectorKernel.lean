import Manuscript.Planar.Projector

/-! §3. The kernel of the moving projector and the uniform inverse on
the compact family of normalized angular loops. -/
noncomputable section
open scoped Matrix
open Set Real
namespace HyperbolicPlane.Profiles.Planar

theorem modelProjector_apply (s r θ : ℝ) (v : V 2) :
    modelProjector s r θ *ᵥ v = v - dot (angularDirection s r θ) v • angularDirection s r θ := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, modelProjector, dotProduct, dot, Fin.sum_univ_two] <;> ring

theorem modelProjector_kernel (s r θ : ℝ) (v : V 2) :
    modelProjector s r θ *ᵥ v = 0 ↔ v ∈ Submodule.span ℝ {angularDirection s r θ} := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rw [modelProjector_apply, sub_eq_zero]
    exact fun h => ⟨_,h.symm⟩
  · rintro ⟨a,rfl⟩
    have hu : dot (angularDirection s r θ) (angularDirection s r θ) = 1 := by
      rw [angularDirection, rotate_dot, unitLoop_unit]
    rw [Matrix.mulVec_smul, modelProjector_apply, hu, one_smul, sub_self, smul_zero]

theorem modelMean_kernel (s r : ℝ) (v : V 2) :
    modelMean (s,r) *ᵥ v = 0 ↔ ∀ θ, v ∈ Submodule.span ℝ {angularDirection s r θ} := by
  constructor
  · intro hv
    have hu : IsUnit (modelMean (s,r)) := model_mean_isUnit s r
    have h := Matrix.mulVec_injective_iff_isUnit.mpr hu (hv.trans (Matrix.mulVec_zero _).symm)
    exact fun θ => h.symm ▸ Submodule.zero_mem _
  · intro hv
    have hz (θ) := (modelProjector_kernel s r θ v).mpr (hv θ)
    have hc : Continuous (angularDirection s r) := by
      have hh := unitLoop_continuous s
      apply continuous_pi
      intro i
      fin_cases i <;> simp [angularDirection,rotate] <;> fun_prop
    let Q : ℝ → Fin 2 → V 2 := modelProjector s r
    have hQ : Continuous Q := continuous_pi fun i => continuous_pi fun j => by
      simp only [Q, modelProjector]
      exact continuous_const.sub
        (((continuous_apply i).comp hc).mul ((continuous_apply j).comp hc))
    have hm : modelMean (s,r) = mean Q := by
      ext i j
      let L := (ContinuousLinearMap.proj j : V 2 →L[ℝ] ℝ).comp
        (ContinuousLinearMap.proj i : (Fin 2 → V 2) →L[ℝ] V 2)
      exact mean_linear L hQ
    let L : (Fin 2 → V 2) →L[ℝ] V 2 := LinearMap.toContinuousLinearMap
      { toFun := fun A => A *ᵥ v
        map_add' := fun A B => Matrix.add_mulVec _ _ _
        map_smul' := fun r A => Matrix.smul_mulVec _ _ _ }
    rw [hm]
    change L (mean Q) = 0
    rw [← mean_linear L hQ, show (fun θ => L (Q θ)) = fun _ => 0 from funext hz]
    simp [mean]

theorem modelMean_inverse_bound :
    ∃ C > (0 : ℝ), ∀ s ∈ Icc (0:ℝ) 1, ∀ r : ℝ, ∀ i j, |(modelMean (s,r))⁻¹ i j| ≤ C := by
  have hn (q : Plane) : (modelMean q).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (model_mean_isUnit q.1 q.2)).ne_zero
  have hh : Continuous (fun q : Plane => (modelMean q)⁻¹) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv]
    exact (modelMean_continuous.matrix_det.inv₀ hn).smul modelMean_continuous.matrix_adjugate
  have hp (s : ℝ) : Function.Periodic (fun r => modelMean (s,r)) (2*π) := by
    intro r
    ext i j
    unfold modelMean
    apply congrArg mean
    funext u
    simp [modelProjector,angularDirection,rotate,Real.cos_add_two_pi,Real.sin_add_two_pi]
  let K : Set Plane := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) (2*π)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hc : Continuous (fun q : Plane => fun i j => (modelMean q)⁻¹ i j) := hh
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 1, lt_max_of_lt_right zero_lt_one, ?_⟩
  intro s hs r i j
  obtain ⟨u,hm,he⟩ := (hp s).exists_mem_Ico₀ Real.two_pi_pos r
  change modelMean (s,r) = modelMean (s,u) at he
  rw [he, ← Real.norm_eq_abs]
  have hu := hC (s,u) ⟨hs,hm.1,hm.2.le⟩
  exact (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans (hu.trans (le_max_left ..)))

end HyperbolicPlane.Profiles.Planar
