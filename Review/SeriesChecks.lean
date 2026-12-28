import Manuscript.SeriesInput

open IndependentApproximation
open scoped ContDiff RealInnerProductSpace


example : 0 < h₀ := by
  exact div_pos (Real.log_pos (by norm_num)) (by norm_num)

example : onStrip none 0 ∧ ¬ onStrip (some 0) 0 := by
  have hp : 0 < h₀ := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  simp [onStrip, hp.le, hp.not_ge]

example : onStrip none h₀ ∧ onStrip (some 0) h₀ ∧
    onStrip (some 0) (-(2*h₀)) ∧ onStrip (some 1) (-(2*h₀)) := by
  have hp : 0 < h₀ := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have h2 : 0 < 2 * h₀ := by positivity
  norm_num [onStrip, abs_of_pos hp, abs_of_pos h2]
  all_goals constructor <;> linarith

example : k 1 none = 1 ∧ k 1 (some 0) = 1 ∧ k 1 (some 1) = 2 ∧
    z 1 (some 1) = 1/2 := by norm_num [k, d, z]

example (f : ℕ → Space) : (∑ i ∈ Finset.Icc 1 2, f i) = f 1 + f 2 := by
  rw [show Finset.Icc 1 2 = ({1,2} : Finset ℕ) by decide]
  simp

example (c : ℝ) : Γ c 0 = 0 ∧ Y c 0 = basis 1 := by
  simp [Γ, Y, q, ρ]

example (c : ℝ) : target c 0 0 (0,0) = 1 ∧ target c 0 1 (0,0) = 0 ∧
    target c 1 1 (0,0) = 1 := by
  simp [target, p, Y, q, ρ, a, basis, EuclideanSpace.inner_single_left, EuclideanSpace.single_apply]

example (lam : ℝ → ℝ) (hl : lam 1 = lam 0) (θ : ℝ) :
    ψ lam 1 θ = ψ lam 0 (2 * θ) := by simp [ψ, hl]

example (t : ℝ) : defectWeight 2 1 0 t = (a t ^ 8)⁻¹ ∧
    defectWeight 2 2 1 t = 1 / 2 ∧ defectWeight 2 2 2 t = a t ^ 8 := by
  norm_num [defectWeight, zpow_ofNat]

example : defectWeight 2 2 0 0 = 1/4 ∧ defectWeight 2 2 3 0 = 2 ∧
    W 1 0 = 6561 := by norm_num [defectWeight, W, a]

example (f : Plane → ℝ) (u : Plane) : mixed 0 0 f u = f u := by
  simp [mixed]

example (f : Plane → ℝ) (t θ : ℝ) :
    mixed 0 1 f (t, θ) = deriv (fun y => f (t,y)) θ := by simp [mixed]

example : cutoff (fun s => Real.smoothTransition (2*s - 1/2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply ContDiff.contDiffOn
    exact Real.smoothTransition.contDiff.comp (by fun_prop)
  · exact fun s _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · intro s hs
    apply Real.smoothTransition.zero_of_nonpos
    linarith [hs.2]
  · intro s hs
    apply Real.smoothTransition.one_of_one_le
    linarith [hs.1]
