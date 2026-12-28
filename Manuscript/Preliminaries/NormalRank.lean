import HyperbolicSpace.Definitions
import HyperbolicPlane.Gauss

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-!
The normal-variation map in §2. The three coordinates of a symmetric
tensor are its 00, 01 and 11 entries. The mixed entry occurs twice in
a contraction, but once in the coordinates of the tensor.
-/

noncomputable section
open Module
open scoped RealInnerProductSpace
namespace HyperbolicPlane.Preliminaries

open Gauss (induced normalPart secondForm)

variable {F : Surface} {p : Plane}

theorem differential_apply (F : Surface) (p : Plane) (z : Plane) :
    fderiv ℝ F p z = z.1 • partialD 0 F p + z.2 • partialD 1 F p := by
  have he : z = z.1 • ((1, 0) : Plane) + z.2 • ((0, 1) : Plane) := by ext <;> simp
  conv_lhs => rw [he, map_add, map_smul, map_smul]
  rfl

theorem partials_independent (hi : Function.Injective (fderiv ℝ F p)) :
    LinearIndependent ℝ (fun i => partialD i F p) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have h : (a 0, a 1) = (0 : Plane) := by
    apply hi
    rw [map_zero, differential_apply]
    simpa only [Fin.sum_univ_two] using ha
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

theorem gram_det_pos (hi : Function.Injective (fderiv ℝ F p)) :
    0 < Gauss.det (induced F) p := by
  have h := (Matrix.posDef_gram_iff_linearIndependent.mpr (partials_independent hi)).det_pos
  rw [Matrix.det_fin_two] at h
  simp only [Matrix.gram_apply] at h
  rw [real_inner_comm (partialD 0 F p) (partialD 1 F p), ← sq] at h
  exact h

theorem normal_finrank (hi : Function.Injective (fderiv ℝ F p)) :
    finrank ℝ (normal F p) = 2 := by
  have hd := (tangent F p).finrank_add_finrank_orthogonal
  change finrank ℝ (tangent F p) + finrank ℝ (normal F p) = finrank ℝ Ambient at hd
  have ht : finrank ℝ (tangent F p) = 2 := by
    simpa using finrank_span_eq_card (partials_independent hi)
  rw [ht, finrank_euclideanSpace, Fintype.card_fin] at hd
  omega

private theorem mem_perp_span {ι : Type} (v : ι → Ambient) (x : Ambient) :
    x ∈ (Submodule.span ℝ (Set.range v))ᗮ ↔ ∀ i, ⟪v i, x⟫ = 0 := by
  rw [Submodule.mem_orthogonal]
  constructor
  · exact fun h i => h _ (Submodule.subset_span (Set.mem_range_self i))
  · intro h y hy
    induction hy using Submodule.span_induction with
    | mem z hz => obtain ⟨i, rfl⟩ := hz; exact h i
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [inner_add_left, h₁, h₂, add_zero]
    | smul _ _ _ h₁ => rw [real_inner_smul_left, h₁, mul_zero]

theorem mem_normal (F : Surface) (p : Plane) (x : Ambient) :
    x ∈ normal F p ↔ ∀ i, ⟪x, partialD i F p⟫ = 0 := by
  unfold normal tangent
  rw [mem_perp_span]
  exact forall_congr' fun i => by rw [real_inner_comm]

theorem normalPart_mem (hi : Function.Injective (fderiv ℝ F p)) (v : Ambient) :
    normalPart F p v ∈ normal F p :=
  (mem_normal ..).mpr (Gauss.normalPart_orthogonal (gram_det_pos hi).ne' v)

theorem forms_mem (hi : Function.Injective (fderiv ℝ F p)) (i : Fin 3) :
    forms F p i ∈ normal F p := by
  fin_cases i <;> exact normalPart_mem hi _

theorem firstNormal_le (hi : Function.Injective (fderiv ℝ F p)) :
    firstNormal F p ≤ normal F p := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact forms_mem hi i

theorem normalPairing_ker (F : Surface) (p : Plane) :
    LinearMap.ker (normalPairing F p) = (firstNormal F p)ᗮ := by
  ext x
  rw [LinearMap.mem_ker, firstNormal, mem_perp_span, funext_iff]
  simp [normalPairing]

theorem normalVariation_range (hi : Function.Injective (fderiv ℝ F p)) :
    LinearMap.range (normalVariation F p) = LinearMap.range (normalPairing F p) := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    exact ⟨v, rfl⟩
  · rintro _ ⟨v, rfl⟩
    refine ⟨(normal F p).orthogonalProjection v, ?_⟩
    ext i
    exact congrArg (fun x : ℝ => -2 * x)
      (Submodule.inner_orthogonalProjection_eq_of_mem_left
        (⟨forms F p i, forms_mem hi i⟩ : normal F p) v)

/-- Rank of ℬ equals the dimension of the first normal space, even if it drops. -/
theorem normalVariation_rank (hi : Function.Injective (fderiv ℝ F p)) :
    finrank ℝ (LinearMap.range (normalVariation F p)) = finrank ℝ (firstNormal F p) := by
  rw [normalVariation_range hi]
  have h := (normalPairing F p).finrank_range_add_finrank_ker
  rw [normalPairing_ker] at h
  exact Nat.add_right_cancel (h.trans (firstNormal F p).finrank_add_finrank_orthogonal.symm)

theorem normalVariation_rank_le (hi : Function.Injective (fderiv ℝ F p)) :
    finrank ℝ (LinearMap.range (normalVariation F p)) ≤ 2 := by
  rw [normalVariation_rank hi, ← normal_finrank hi]
  exact Submodule.finrank_mono (firstNormal_le hi)

/-- Under full normal rank, normal vectors are determined by their three pairings. -/
theorem normalVariation_injective (hr : FullRank F p) :
    Function.Injective (normalVariation F p) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  have hv' : (v : Ambient) ∈ LinearMap.ker (normalPairing F p) := hv
  rw [normalPairing_ker, hr] at hv'
  exact Subtype.ext (inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal v.2 hv'))

end HyperbolicPlane.Preliminaries
