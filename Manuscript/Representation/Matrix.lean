import Manuscript.Representation.Basic

/-! Smooth tame evaluation of matrix inverses on fixed determinant margins. -/
noncomputable section
namespace Manuscript.Relative
open Set Hamilton
open scoped ContDiff
attribute [local instance high] scalar_top

variable {a b : ℝ} [UniformSpace ↥(scalars a b)]
  {E : Type} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
variable {C : Chart a b E} {f g : E → Plane → ℝ} {P : Prop}
namespace Rep

theorem sum {ι : Type} (s : Finset ι) {u : ι → E → Plane → ℝ}
    (h : ∀ i, Rep C (u i) P) : Rep C (fun x p => ∑ i ∈ s, u i x p) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero C P
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem prod {ι : Type} (s : Finset ι) {u : ι → E → Plane → ℝ}
    (h : ∀ i, Rep C (u i)) : Rep C (fun x p => ∏ i ∈ s, u i x p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact const C 1
  | @insert i s hi ih => simp only [Finset.prod_insert hi]; exact (h i).mul ih

theorem inv (hf : Rep C f) {δ : ℝ} (hδ : 0 < δ)
    (hm : ∀ x ∈ C.region, ∀ p ∈ strip a b, δ ≤ |f x p|) :
    Rep C (fun x p => (f x p)⁻¹) := by
  let ψ : ℝ → ℝ := fun t => t/(t^2 + (1-Real.smoothTransition (t^2/δ^2)))
  have hn (t : ℝ) : t^2 + (1-Real.smoothTransition (t^2/δ^2)) ≠ 0 := by
    by_cases ht : t = 0
    · simp [ht]
    · have hl := Real.smoothTransition.le_one (x := t^2/δ^2)
      nlinarith [sq_pos_of_ne_zero ht]
  have hs : ContDiff ℝ ∞ ψ := contDiff_id.div ((contDiff_id.pow 2).add (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_id.pow 2).div_const _)))) hn
  apply (hf.comp hs).congr
  intro x hx p hp
  have h := hm x hx p hp
  have hsq := pow_le_pow_left₀ hδ.le h 2
  rw [sq_abs] at hsq
  change ψ (f x p) = _
  unfold ψ
  rw [Real.smoothTransition.one_of_one_le ((one_le_div (sq_pos_of_pos hδ)).mpr hsq)]
  field_simp [abs_pos.mp (hδ.trans_le h)]; ring

theorem div (hf : Rep C f P) (hg : Rep C g) {δ : ℝ} (hδ : 0 < δ)
    (hm : ∀ x ∈ C.region, ∀ p ∈ strip a b, δ ≤ |g x p|) :
    Rep C (fun x p => f x p / g x p) P := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv hδ hm)

theorem div_const (hf : Rep C f P) (c : ℝ) :
    Rep C (fun x p => f x p / c) P := by
  simp only [div_eq_mul_inv]
  exact hf.mul (const C _)

theorem det {n : ℕ} {A : E → Plane → Matrix (Fin n) (Fin n) ℝ}
    (ha : ∀ i j, Rep C (fun x p => A x p i j)) :
    Rep C (fun x p => (A x p).det) := by
  simp only [Matrix.det_apply']
  apply sum
  intro σ
  apply (const C _).mul
  exact prod _ (fun i => ha (σ i) i)

theorem adjugate {n : ℕ} {A : E → Plane → Matrix (Fin (n+1)) (Fin (n+1)) ℝ}
    (ha : ∀ i j, Rep C (fun x p => A x p i j)) (i j : Fin (n+1)) :
    Rep C (fun x p => (A x p).adjugate i j) := by
  simp only [Matrix.adjugate_fin_succ_eq_det_submatrix]
  apply (const C _).mul
  exact det fun k l => ha (j.succAbove k) (i.succAbove l)

theorem matrix_inv {n : ℕ} {A : E → Plane → Matrix (Fin (n+1)) (Fin (n+1)) ℝ}
    (ha : ∀ i j, Rep C (fun x p => A x p i j)) {δ : ℝ} (hδ : 0 < δ)
    (hm : ∀ x ∈ C.region, ∀ p ∈ strip a b, δ ≤ |(A x p).det|) (i j : Fin (n+1)) :
    Rep C (fun x p => (A x p)⁻¹ i j) := by
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  exact ((det ha).inv hδ hm).mul (adjugate ha i j)

end Rep
end Manuscript.Relative
