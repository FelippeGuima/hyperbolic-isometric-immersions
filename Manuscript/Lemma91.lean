import Manuscript.Normal

/-! Assembly of Lemma 9.1. No derivative bound stronger than the manuscript's
strict Jacobian condition appears in the statement. -/
noncomputable section
open scoped ContDiff Real
open HyperbolicSpace.Annulus HyperbolicSpace.Ribbon
namespace Manuscript

variable {δ l : ℝ}

theorem bent_periodic (hD : ∀ p, 0 < jac δ l p) : IsPeriodic (bent δ l) := by
  intro u t
  obtain ⟨η,rfl⟩ := (angularBijective l (h δ u) (fun η => hD (u,η))).2 t
  change bent δ l (u, theta δ l (u,η) + 2 * π) = bent δ l (shear (theta δ l) (u,η))
  rw [← theta_shift, bent_shear hD]
  exact (bent_shear hD (u,η+2*π)).trans (reference_periodic δ l u η)

theorem bent_radial_periodic (hδ : 0 < δ) (hD : ∀ p, 0 < jac δ l p) (t : ℝ) :
    Function.Periodic (fun u => bent δ l (u,t)) (2 * π * δ) := by
  intro u
  obtain ⟨η,rfl⟩ := (angularBijective l (h δ u) (fun η => hD (u,η))).2 t
  change bent δ l (u + 2 * π * δ, theta δ l (u,η)) = bent δ l (shear (theta δ l) (u,η))
  have he : theta δ l (u + 2*π*δ,η) = theta δ l (u,η) := theta_radial_periodic hδ l η u
  rw [bent_shear hD, ← he]
  exact (bent_shear hD (u + 2 * π * δ,η)).trans (reference_radial_periodic hδ l η u)

theorem bent_reflect (hD : ∀ p, 0 < jac δ l p) (u t : ℝ) :
    bent δ l (u,-t) = reflect4 (bent δ l (u,t)) := by
  obtain ⟨η, rfl⟩ := (angularBijective l (h δ u) (fun η => hD (u,η))).2 t
  change bent δ l (u,-theta δ l (u,η)) = reflect4 (bent δ l (shear (theta δ l) (u,η)))
  rw [bent_shear hD, ← theta_neg]
  exact (bent_shear hD (u,-η)).trans (reference_neg δ l u η)

theorem bent_equivariant (hD : ∀ p, 0 < jac δ l p) : IsEquivariant (bent δ l) := by
  rintro ⟨u,t⟩ i
  change bent δ l (u,-t) i = _
  rw [bent_reflect hD]
  fin_cases i <;> simp [reflectionSign, reflect4]

theorem flatReference_of_jac (hδ : 0 < δ) (hD : ∀ p, 0 < jac δ l p) :
    flatReference δ (bent δ l) := by
  refine ⟨bent_smooth hD, bent_periodic hD, bent_equivariant hD,
    bent_radial_periodic hδ hD, fun p => ⟨bent_metric hδ hD p,
      (bent_metric hδ hD p).injective, bent_independent hδ hD p, ?_⟩⟩
  obtain ⟨q,rfl⟩ := (shearBijective hD).2 p
  exact ⟨0, 2 * du (theta δ l) q, bent_annihilator hD q, by simp⟩

/-- Lemma 9.1, including each λ in the closed parameter interval. -/
theorem flatRibbons : Lemma91 :=
  fun _ hw _ hδ hd _ hl => flatReference_of_jac hδ (jac_pos hw hδ hd hl)

theorem first_ribbon (δ u t : ℝ) :
    bent δ 0 (u,t) = ![Real.cos t, Real.sin t, h δ u, z δ u] := by
  have hs : shear (theta δ 0) = id := funext fun p => Prod.ext rfl (theta_zero δ p)
  have he : unshear (theta δ 0) (u,t) = (u,t) := by
    rw [unshear, hs]
    exact Function.leftInverse_invFun Function.injective_id (u,t)
  rw [bent, Function.comp_apply, he, reference_zero]

theorem last_ribbon (δ u t : ℝ) :
    bent δ (π/2) (u,t) =
      ![-Real.cos (3*t)/3, Real.sin (3*t)/3, -h δ u, z δ u] := by
  have hs : shear (theta δ (π/2)) = id :=
    funext fun p => Prod.ext rfl (theta_pi_div_two δ p)
  have he : unshear (theta δ (π/2)) (u,t) = (u,t) := by
    rw [unshear, hs]
    exact Function.leftInverse_invFun Function.injective_id (u,t)
  rw [bent, Function.comp_apply, he, reference_pi_div_two]

end Manuscript
