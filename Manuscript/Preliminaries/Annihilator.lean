import HyperbolicSpace.Definitions
import Manuscript.Preliminaries.NormalRank

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! The annihilating tensor in §2 and the pointwise normal solve. -/

noncomputable section
open Module
open scoped RealInnerProductSpace
namespace HyperbolicPlane.Preliminaries

variable {F : Surface} {p : Plane} {Q : SymEntries ℝ}

theorem shape_range (F : Surface) (p : Plane) :
    LinearMap.range (shape F p) = firstNormal F p := by
  apply le_antisymm
  · have h (i : Fin 3) : forms F p i ∈ firstNormal F p :=
      Submodule.subset_span (Set.mem_range_self i)
    rintro _ ⟨q, rfl⟩
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (h 0))
      (Submodule.smul_mem _ _ (h 1))) (Submodule.smul_mem _ _ (h 2))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨![1, 0, 0], by simp [shape]⟩
    · exact ⟨![0, 1/2, 0], by simp [shape]⟩
    · exact ⟨![0, 0, 1], by simp [shape]⟩

theorem annihilator_finrank (hi : Function.Injective (fderiv ℝ F p)) (hr : FullRank F p) :
    finrank ℝ (LinearMap.ker (shape F p)) = 1 := by
  have h := (shape F p).finrank_range_add_finrank_ker
  rw [shape_range, hr, normal_finrank hi, Module.finrank_pi, Fintype.card_fin] at h
  omega

/-- The relation Q⁰⁰α₀₀ + 2Q⁰¹α₀₁ + Q¹¹α₁₁ = 0 has one nonzero
solution up to scale. No particular pair of normal components is fixed. -/
theorem exists_annihilator (hi : Function.Injective (fderiv ℝ F p)) (hr : FullRank F p) :
    ∃ q : SymEntries ℝ, q ≠ 0 ∧ shape F p q = 0 ∧
      ∀ r : SymEntries ℝ, shape F p r = 0 → ∃ c : ℝ, c • q = r := by
  obtain ⟨q, hq, h⟩ := finrank_eq_one_iff'.mp (annihilator_finrank hi hr)
  refine ⟨q, fun hz => hq (Subtype.ext hz), q.2, fun r hr' => ?_⟩
  obtain ⟨c, hc⟩ := h ⟨r, hr'⟩
  exact ⟨c, congrArg Subtype.val hc⟩

theorem contract_self_ne (hq : Q ≠ 0) : contract Q Q ≠ 0 := by
  intro h
  change Q 0 * Q 0 + 2 * Q 1 * Q 1 + Q 2 * Q 2 = 0 at h
  apply hq
  ext i
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl | rfl | rfl <;> rw [Pi.zero_apply] <;>
    nlinarith [sq_nonneg (Q 0), sq_nonneg (Q 1), sq_nonneg (Q 2)]

theorem contract_ker_finrank (hq : Q ≠ 0) :
    finrank ℝ (LinearMap.ker (contract Q)) = 2 := by
  have hr : LinearMap.range (contract Q) = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro x
    exact ⟨(x / contract Q Q) • Q, by
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ (contract_self_ne hq)]⟩
  have h := (contract Q).finrank_range_add_finrank_ker
  rw [hr, finrank_top, finrank_self, Module.finrank_pi, Fintype.card_fin] at h
  omega

theorem contract_normalPairing (F : Surface) (p : Plane) (q : SymEntries ℝ) (v : Ambient) :
    contract q (normalPairing F p v) = -2 * ⟪shape F p q, v⟫ := by
  simp only [contract, shape, normalPairing, LinearMap.coe_mk, AddHom.coe_mk,
    inner_add_left, real_inner_smul_left]
  ring

theorem image_le_contract_ker (hQ : shape F p Q = 0) :
    LinearMap.range (normalVariation F p) ≤ LinearMap.ker (contract Q) := by
  rintro _ ⟨v, rfl⟩
  change contract Q (normalPairing F p v) = 0
  rw [contract_normalPairing, hQ, inner_zero_left, mul_zero]

/-- This inclusion is an equality since both spaces have dimension two. -/
theorem image_eq_contract_ker (hi : Function.Injective (fderiv ℝ F p)) (hr : FullRank F p)
    (hq : Q ≠ 0) (hQ : shape F p Q = 0) :
    LinearMap.range (normalVariation F p) = LinearMap.ker (contract Q) := by
  apply Submodule.eq_of_le_of_finrank_eq (image_le_contract_ker hQ)
  rw [normalVariation_rank hi, hr, normal_finrank hi, contract_ker_finrank hq]

/-- The single scalar condition is equivalent to the existence of a
unique normal vector producing the prescribed residual. -/
theorem normal_solve_iff (hi : Function.Injective (fderiv ℝ F p)) (hr : FullRank F p)
    (hq : Q ≠ 0) (hQ : shape F p Q = 0) (r : SymEntries ℝ) :
    contract Q r = 0 ↔ ∃! ν : normal F p, normalVariation F p ν = r := by
  rw [← LinearMap.mem_ker, ← image_eq_contract_ker hi hr hq hQ]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v, rfl, fun _ h => normalVariation_injective hr h⟩
  · exact fun h => h.exists

end HyperbolicPlane.Preliminaries
