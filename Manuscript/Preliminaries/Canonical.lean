import HyperbolicSpace.Definitions
import Manuscript.Preliminaries.Smooth

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-!
A smooth choice of annihilator on the full-rank region of the patch.
Append the three prescribed entries, with two zero tangent pairings, as
a new column of the five-row system. Its determinant is a linear form on
symmetric tensors. The coefficient of the mixed entry gives twice Q⁰¹.
-/

noncomputable section
open scoped Matrix ContDiff RealInnerProductSpace
namespace HyperbolicPlane.Preliminaries

open private smooth_system from Manuscript.Preliminaries.Smooth
open private system_injective_iff from Manuscript.Preliminaries.NormalSolve

variable {F : Surface} {p : Plane}

private theorem canonical_contract (F : Surface) (p : Plane) (r : SymEntries ℝ) :
    contract (canonicalQ F p) r = (bordered F p r).det := by
  have hr : r = r 0 • (![1,0,0] : SymEntries ℝ) + r 1 • (![0,1,0] : SymEntries ℝ) +
      r 2 • (![0,0,1] : SymEntries ℝ) := by
    ext i
    fin_cases i <;> simp
  change _ = obstruction F p r
  conv_rhs => rw [hr, map_add, map_add, map_smul, map_smul, map_smul]
  simp [contract, canonicalQ]
  ring

private theorem bordered_apply (F : Surface) (p : Plane) (r : SymEntries ℝ) (x : Fin 5 → ℝ) :
    bordered F p r *ᵥ x =
      x 0 • augmented 0 r + system F p *ᵥ (fun j => x j.succ) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Fin.sum_univ_succ]
  simp [bordered, Matrix.updateCol_ne, padded, mul_comm]

private theorem det_ne_iff (A : Matrix (Fin 5) (Fin 5) ℝ) :
    A.det ≠ 0 ↔ ∀ v, A *ᵥ v = 0 → v = 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  change Function.Injective A.mulVecLin ↔ _
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rfl

private theorem canonical_vanish (F : Surface) (p : Plane) (v : normal F p) :
    contract (canonicalQ F p) (normalVariation F p v) = 0 := by
  rw [canonical_contract]
  by_contra hd
  let x : Fin 5 → ℝ := Fin.cons (-1 : ℝ) (v : Ambient).ofLp
  have hx : bordered F p (normalVariation F p v) *ᵥ x = 0 := by
    rw [bordered_apply, ← system_normal]
    have he : (fun j : Fin 4 => x j.succ) = (v : Ambient).ofLp := by
      ext j
      simp [x]
    rw [he]
    simp [x]
  have h := congrFun ((det_ne_iff _).mp hd x hx) 0
  norm_num [x] at h

theorem shape_canonicalQ (hi : Function.Injective (fderiv ℝ F p)) :
    shape F p (canonicalQ F p) = 0 := by
  let a := shape F p (canonicalQ F p)
  have ha : a ∈ normal F p := by
    apply firstNormal_le hi
    rw [← shape_range]
    exact ⟨_, rfl⟩
  have h : contract (canonicalQ F p) (normalPairing F p a) = 0 :=
    canonical_vanish F p ⟨a, ha⟩
  rw [contract_normalPairing] at h
  exact inner_self_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by norm_num))

private theorem bordered_ne (hr : FullRank F p) {q : SymEntries ℝ}
    (hq : q ≠ 0) (hQ : shape F p q = 0) : (bordered F p q).det ≠ 0 := by
  rw [det_ne_iff]
  intro x hx
  let y : Ambient := WithLp.toLp 2 (fun j : Fin 4 => x j.succ)
  rw [bordered_apply, ← show y.ofLp = (fun j : Fin 4 => x j.succ) from rfl,
    system_apply] at hx
  have h : x 0 • q + normalPairing F p y = 0 := by
    ext i
    fin_cases i
    · exact congrFun hx 2
    · exact congrFun hx 3
    · exact congrFun hx 4
  have hc := congrArg (contract q) h
  rw [map_add, map_smul, contract_normalPairing, hQ, inner_zero_left, mul_zero,
    add_zero, map_zero, smul_eq_mul] at hc
  have h0 := (mul_eq_zero.mp hc).resolve_right (contract_self_ne hq)
  rw [h0, zero_smul, zero_add, ← system_apply] at hx
  have hy := (system_injective_iff F p).mp (systemGram_ne hr)
    (hx.trans (Matrix.mulVec_zero _).symm)
  ext i
  cases i using Fin.cases with
  | zero => exact h0
  | succ i => exact congrFun hy i

theorem canonicalQ_ne (hi : Function.Injective (fderiv ℝ F p)) (hr : FullRank F p) :
    canonicalQ F p ≠ 0 := by
  obtain ⟨q, hq, hQ, _⟩ := exists_annihilator hi hr
  intro hz
  have hd := bordered_ne hr hq hQ
  rw [← canonical_contract, hz] at hd
  simp [contract] at hd

theorem smooth_canonicalQ (hF : ContDiffAt ℝ ∞ F p) (hi : Function.Injective (fderiv ℝ F p)) :
    ContDiffAt ℝ ∞ (canonicalQ F) p := by
  have hb (r : SymEntries ℝ) (i j : Fin 5) :
      ContDiffAt ℝ ∞ (fun q => bordered F q r i j) p := by
    cases j using Fin.cases with
    | zero =>
      simp only [bordered, Matrix.updateCol_self]
      exact contDiffAt_const
    | succ j =>
      simp [bordered, Matrix.updateCol_ne, padded]
      exact smooth_system hF hi i j
  have hd (r : SymEntries ℝ) : ContDiffAt ℝ ∞ (fun q => obstruction F q r) p := by
    change ContDiffAt ℝ ∞ (fun q => (bordered F q r).det) p
    simp only [Matrix.det_apply']
    exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => hb r (σ i) i)
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact hd ![1,0,0]
  · exact (hd ![0,1,0]).div_const 2
  · exact hd ![0,0,1]

end HyperbolicPlane.Preliminaries
