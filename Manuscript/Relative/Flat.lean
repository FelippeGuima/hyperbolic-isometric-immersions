import Manuscript.Relative.Scalars

/-! # Scalar fields flat at both endpoints -/

noncomputable section
open Set
open scoped ContDiff
namespace Manuscript.Relative

variable {a b : ℝ}

private theorem flat_zero : flat a b (0 : Plane → ℝ) := by
  intro u _ θ n
  change iteratedFDerivWithin ℝ n (fun _ => (0:ℝ)) (strip a b) (u,θ) = 0
  simp [iteratedFDerivWithin_zero_fun]

private theorem flat_degenerate (h : ¬a < b) {f : Plane → ℝ} (hf : f ∈ scalars a b)
    (hz : flat a b f) : f = 0 := by
  funext p
  by_cases hp : p ∈ strip a b
  · have he : p.1 = a := le_antisymm (hp.2.trans (le_of_not_gt h)) hp.1
    have h₀ := hz p.1 (.inl he) p.2 0
    rw [Prod.mk.eta] at h₀
    exact norm_eq_zero.mp (by rw [← norm_iteratedFDerivWithin_zero (𝕜 := ℝ) (s := strip a b),
      h₀, norm_zero])
  · exact (mem_scalars.mp hf).2 p hp

def flatFields (a b : ℝ) : Submodule ℝ (Plane → ℝ) where
  carrier := {f | f ∈ scalars a b ∧ flat a b f}
  zero_mem' := ⟨(scalars a b).zero_mem,flat_zero⟩
  add_mem' := by
    rintro f g ⟨hf,hz⟩ ⟨hg,hw⟩
    refine ⟨(scalars a b).add_mem hf hg,?_⟩
    by_cases h : a < b
    · intro u hu θ n
      have hp : (u,θ) ∈ strip a b := by
        change u ∈ Icc a b
        rcases hu with rfl | rfl <;> exact ⟨by linarith,by linarith⟩
      rw [iteratedFDerivWithin_add_apply
        (contDiffOn_infty.mp (mem_scalars.mp hf).1.1 n _ hp)
        (contDiffOn_infty.mp (mem_scalars.mp hg).1.1 n _ hp) (strip_uniqueDiff h) hp,
        hz u hu θ n, hw u hu θ n, add_zero]
    · rw [flat_degenerate h hf hz,flat_degenerate h hg hw,add_zero]
      exact flat_zero
  smul_mem' := by
    rintro c f ⟨hf,hz⟩
    refine ⟨(scalars a b).smul_mem c hf,?_⟩
    by_cases h : a < b
    · intro u hu θ n
      have hp : (u,θ) ∈ strip a b := by
        change u ∈ Icc a b
        rcases hu with rfl | rfl <;> exact ⟨by linarith,by linarith⟩
      rw [iteratedFDerivWithin_const_smul_apply
        (contDiffOn_infty.mp (mem_scalars.mp hf).1.1 n _ hp) (strip_uniqueDiff h) hp,
        hz u hu θ n,smul_zero]
    · rw [flat_degenerate h hf hz,smul_zero]
      exact flat_zero

theorem mem_flatFields {f : Plane → ℝ} :
    f ∈ flatFields a b ↔ f ∈ scalars a b ∧ flat a b f := Iff.rfl

def flatInclusion (a b : ℝ) : flatFields a b →ₗ[ℝ] scalars a b :=
  Submodule.inclusion (fun _ h => (mem_flatFields.mp h).1)

theorem flatGrading (h : a < b) : Grading.OnSpace (strip a b) (flatFields a b) :=
  ⟨strip_uniqueDiff h,fun f => (scalarGrading h).smooth (flatInclusion a b f),
    fun k f => (scalarGrading h).bounded k (flatInclusion a b f)⟩

theorem flatInclusion_norm (h : a < b) (k : ℕ) (f : flatFields a b) :
    (scalarGrading h).norm k (flatInclusion a b f) = (flatGrading h).norm k f := rfl

end Manuscript.Relative
