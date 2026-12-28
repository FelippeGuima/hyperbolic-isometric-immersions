import Manuscript.Seed
import Manuscript.Preliminaries.Compatibility

/-! §3.  First variation at the short plane and the obstruction along a ruling. -/

noncomputable section
open scoped ContDiff RealInnerProductSpace
namespace IndependentApproximation

open HyperbolicPlane (partialD metricVariation)
open HyperbolicPlane.Gauss (normalPart secondForm)
open HyperbolicPlane.Preliminaries

variable {c : ℝ}

theorem coord_eq_partialD {F : Plane → Space} {u : Plane} (h : DifferentiableAt ℝ F u)
    (i : Fin 2) : partialCoord i F u = partialD i F u := by
  fin_cases i
  · exact (h.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_id' u.1).prodMk
      (hasDerivAt_const u.1 u.2))).deriv
  · exact (h.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_const u.2 u.1).prodMk
      (hasDerivAt_id' u.2))).deriv

private theorem seed_dt (hc : 0 < c) (hc1 : c < 1) (u : Plane) :
    partialD 0 (seedMap c) u = Y c u.1 := by
  rw [← coord_eq_partialD ((contDiff_seedMap hc hc1).differentiable (by simp) u),
    seedMap_dt hc hc1]

private theorem seed_dx (hc : 0 < c) (hc1 : c < 1) (u : Plane) :
    partialD 1 (seedMap c) u = c • basis 0 := by
  rw [← coord_eq_partialD ((contDiff_seedMap hc hc1).differentiable (by simp) u),
    seedMap_dx]

theorem seed_injective (hc : 0 < c) (hc1 : c < 1) (u : Plane) :
    Function.Injective (fderiv ℝ (seedMap c) u) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  rw [differential_apply, seed_dt hc hc1, seed_dx hc hc1] at hv
  have hv₁ := congrArg (fun w : Space => w 1) hv
  simp [Y, basis, EuclideanSpace.single_apply, (q_pos hc hc1 u.1).ne'] at hv₁
  have hv₀ := congrArg (fun w : Space => w 0) hv
  simp [hv₁, basis, EuclideanSpace.single_apply, hc.ne'] at hv₀
  exact Prod.ext hv₁ hv₀

private theorem coord_zero_partial {F : Plane → Space} {u : Plane} (h : DifferentiableAt ℝ F u)
    (i : Fin 2) (l : Fin 4) (hzero : ∀ v, F v l = 0) : partialD i F u l = 0 := by
  let L := EuclideanSpace.proj (𝕜 := ℝ) l
  have hL : L ∘ F = fun _ => 0 := funext hzero
  have hd := (L.hasFDerivAt.comp u h.hasFDerivAt).fderiv
  simp only [hL, fderiv_fun_const] at hd
  exact congrArg (fun A : Plane →L[ℝ] ℝ => A (if i = 0 then (1,0) else (0,1))) hd.symm

theorem seed_secondForm (hc : 0 < c) (hc1 : c < 1) (u : Plane) (i j : Fin 2) :
    secondForm (seedMap c) u i j = 0 := by
  have hd := (contDiff_seedMap hc hc1).differentiable (by simp)
  have h₂ (l : Fin 4) (hl : ∀ v, seedMap c v l = 0) :
      secondForm (seedMap c) u i j l = 0 := by
    have hp (v : Plane) (m : Fin 2) := coord_zero_partial (hd v) m l hl
    have hdj := (HyperbolicPlane.DifferentialInverse.smooth_partial
      (contDiff_seedMap hc hc1).contDiffAt (p := u) j).differentiableAt (by simp)
    have hpp := coord_zero_partial hdj i l (fun v => hp v j)
    simp [secondForm, normalPart, hp, hpp]
  have hperp := (mem_normal (seedMap c) u (secondForm (seedMap c) u i j)).mp
    (normalPart_mem (seed_injective hc hc1 u) _)
  have hx := hperp 1
  rw [seed_dx hc hc1] at hx
  simp [hc.ne', basis, PiLp.inner_apply, EuclideanSpace.single_apply] at hx
  have ht := hperp 0
  rw [seed_dt hc hc1, Y, real_inner_smul_right, inner_add_right, real_inner_smul_right] at ht
  simp [basis, PiLp.inner_apply, EuclideanSpace.single_apply, (q_pos hc hc1 u.1).ne', hx] at ht
  have hv (v : Plane) : inCurvePlane (seedMap c v) := by
    change seedMap c v ∈ {w | inCurvePlane w}
    rw [← seedMap_range hc hc1]
    exact Set.mem_range_self v
  ext l
  fin_cases l
  · exact hx
  · exact ht
  · exact h₂ 2 fun v => (hv v).1
  · exact h₂ 3 fun v => (hv v).2

theorem seed_normal_variation (hc : 0 < c) (hc1 : c < 1) {W : Plane → Space}
    (hW : Differentiable ℝ W) (hn : ∀ u, W u ∈ normal (seedMap c) u) :
    metricVariation (seedMap c) W = 0 := by
  have hp : paired (seedMap c) W = fun _ _ => 0 :=
    funext fun u => funext ((mem_normal ..).mp (hn u))
  ext u i
  rw [normal_metric_variation (contDiff_seedMap hc hc1).contDiffAt
    (seed_injective hc hc1 u) (hW u), hp]
  fin_cases i <;>
    simp [normalPairing, forms, seed_secondForm hc hc1, symNabla, nabla, partialD]

theorem seed_variation_xx (hc : 0 < c) (hc1 : c < 1) {W : Plane → Space}
    {t x : ℝ} (hW : DifferentiableAt ℝ W (t,x)) :
    metricVariation (seedMap c) W (t,x) 2 =
      2 * c * deriv (fun y => W (t,y) 0) x := by
  have hd : HasDerivAt (fun y => W (t,y) 0) (partialD 1 W (t,x) 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.comp_hasDerivAt x
      (hW.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x)))
  simp [metricVariation, seed_dx hc hc1, basis, PiLp.inner_apply,
    EuclideanSpace.single_apply, hd.deriv, mul_assoc, mul_comm, mul_left_comm]

theorem seed_ruling_obstruction (hc : 0 < c) (hc1 : c < 1) {W : Plane → Space} {t : ℝ}
    (hW : ∀ x, DifferentiableAt ℝ W (t,x))
    (he : ∀ x, metricVariation (seedMap c) W (t,x) 2 = a t ^ 2 - c ^ 2)
    (B : ℝ) : ∃ x, B < ‖W (t,x)‖ := by
  let f : ℝ → ℝ := fun x => W (t,x) 0
  let d := (a t ^ 2 - c ^ 2) / (2*c)
  have hd : 0 < d := div_pos (seed_defect_pos hc hc1 t) (by positivity)
  have hf (x : ℝ) : HasDerivAt f d x := by
    have he' : deriv f x = d := (eq_div_iff (by positivity : 2*c ≠ 0)).mpr
      ((mul_comm ..).trans ((seed_variation_xx hc hc1 (hW x)).symm.trans (he x)))
    rw [← he']
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.comp_hasDerivAt x
      ((hW x).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x)))).differentiableAt.hasDerivAt
  have hg (x : ℝ) : HasDerivAt (fun y => f y - y*d) 0 x := by
    simpa using (hf x).sub ((hasDerivAt_id' x).mul_const d)
  let x := (B + 1 - f 0) / d
  have hi := is_const_of_deriv_eq_zero (fun y => (hg y).differentiableAt)
    (fun y => (hg y).deriv) x 0
  have hx : x * d = B + 1 - f 0 := div_mul_cancel₀ _ hd.ne'
  refine ⟨x, lt_of_lt_of_le ?_ (PiLp.norm_apply_le (W (t,x)) 0)⟩
  change B < ‖f x‖
  rw [Real.norm_eq_abs]
  exact lt_of_lt_of_le (by linarith : B < f x) (le_abs_self _)

end IndependentApproximation
