import HyperbolicSpace.Definitions
import Manuscript.Preliminaries.Compatibility

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-!
A formula for the normal correction in §2, valid without selecting any
particular independent pair from the three normal vectors. The first
two rows of the system impose normality. The last three impose ℬν = r.
-/

noncomputable section
open Module
open scoped Matrix RealInnerProductSpace
namespace HyperbolicPlane.Preliminaries

variable {F : Surface} {p : Plane}

def systemGram (F : Surface) (p : Plane) : Matrix (Fin 4) (Fin 4) ℝ :=
  (system F p)ᵀ * system F p

def normalSolve (F : Surface) (p : Plane) (r : SymEntries ℝ) : Ambient :=
  WithLp.toLp 2 ((systemGram F p)⁻¹ *ᵥ ((system F p)ᵀ *ᵥ augmented 0 r))

theorem system_apply (F : Surface) (p : Plane) (v : Ambient) :
    system F p *ᵥ v.ofLp = augmented (lowerVec F p v) (normalPairing F p v) := by
  have h (i : Fin 5) : (system F p *ᵥ v.ofLp) i = ⟪rowFamily F p i, v⟫ := by
    simp [system, Matrix.mulVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  ext i
  rw [h]
  fin_cases i <;> simp [rowFamily, augmented, lowerVec, normalPairing,
    real_inner_smul_right, real_inner_comm]

theorem system_normal (F : Surface) (p : Plane) (v : normal F p) :
    system F p *ᵥ (v : Ambient).ofLp = augmented 0 (normalVariation F p v) := by
  have hv : lowerVec F p v = 0 := funext ((mem_normal F p v).mp v.2)
  rw [system_apply, hv]
  rfl

private theorem system_eq_zero (F : Surface) (p : Plane) (v : Ambient)
    (h : system F p *ᵥ v.ofLp = 0) :
    v ∈ normal F p ∧ normalPairing F p v = 0 := by
  rw [system_apply] at h
  constructor
  · rw [mem_normal]
    intro i
    fin_cases i
    · exact congrFun h 0
    · exact congrFun h 1
  · ext i
    fin_cases i
    · exact congrFun h 2
    · exact congrFun h 3
    · exact congrFun h 4

private theorem system_injective_iff (F : Surface) (p : Plane) :
    (systemGram F p).det ≠ 0 ↔ Function.Injective (system F p).mulVec := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  change Function.Injective (systemGram F p).mulVecLin ↔ Function.Injective (system F p).mulVecLin
  rw [← LinearMap.ker_eq_bot, ← LinearMap.ker_eq_bot, systemGram,
    Matrix.ker_mulVecLin_transpose_mul_self]

theorem systemGram_ne (hr : FullRank F p) : (systemGram F p).det ≠ 0 := by
  rw [system_injective_iff]
  change Function.Injective (system F p).mulVecLin
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  let v : Ambient := WithLp.toLp 2 x
  obtain ⟨hv, hb⟩ := system_eq_zero F p v hx
  have h : (⟨v, hv⟩ : normal F p) = 0 := normalVariation_injective hr
    (hb.trans (map_zero (normalVariation F p)).symm)
  exact congrArg (fun y : normal F p => (y : Ambient).ofLp) h

theorem fullRank_iff_systemGram_ne (hi : Function.Injective (fderiv ℝ F p)) :
    FullRank F p ↔ (systemGram F p).det ≠ 0 := by
  refine ⟨systemGram_ne, fun hd => ?_⟩
  have hinj : Function.Injective (normalVariation F p) := by
    intro v w hvw
    have h := (system_injective_iff F p).mp hd
      (show system F p *ᵥ (v : Ambient).ofLp = system F p *ᵥ (w : Ambient).ofLp by
        rw [system_normal, system_normal, hvw])
    exact Subtype.ext (congrArg (WithLp.toLp 2) h)
  exact Submodule.eq_of_le_of_finrank_eq (firstNormal_le hi)
    ((normalVariation_rank hi).symm.trans (LinearMap.finrank_range_of_inj hinj))

theorem normalSolve_left_inverse (hr : FullRank F p) (v : normal F p) :
    normalSolve F p (normalVariation F p v) = v := by
  rw [normalSolve, ← system_normal, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  change WithLp.toLp 2 (((systemGram F p)⁻¹ * systemGram F p) *ᵥ (v : Ambient).ofLp) = _
  rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (systemGram_ne hr)),
    Matrix.one_mulVec]
  rfl

/-- Compatibility suffices for the explicit normal solve to have both
the required normality and the required metric contribution. -/
theorem normalSolve_spec (hi : Function.Injective (fderiv ℝ F p)) (hr : FullRank F p)
    {Q : SymEntries ℝ} (hq : Q ≠ 0) (hQ : shape F p Q = 0)
    {r : SymEntries ℝ} (hc : contract Q r = 0) :
    normalSolve F p r ∈ normal F p ∧ normalPairing F p (normalSolve F p r) = r := by
  obtain ⟨v, rfl⟩ := ((normal_solve_iff hi hr hq hQ r).mp hc).exists
  rw [normalSolve_left_inverse hr]
  exact ⟨v.2, rfl⟩

end HyperbolicPlane.Preliminaries
