import Review.IndependentCorrection
open scoped ContDiff InnerProductSpace
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace IndependentCorrection

example : Fintype.card (Input 0) = 1 := by decide
example : Fintype.card (Input 2) = 6 := by decide
example : Fintype.card (Variable 1) = 8 := by decide
example : Fintype.card (Variable 2) = 20 := by decide

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

example (f : Plane → E) (p : Plane) : d 0 0 f p = f p :=
  iteratedFDeriv_zero_apply _
example (f : Plane → E) (p : Plane) : d 1 0 f p = fderiv ℝ f p (1, 0) := by
  simp [d, iteratedFDeriv_one_apply]
example (f : Plane → E) (p : Plane) : d 0 1 f p = fderiv ℝ f p (0, 1) := by
  simp [d, iteratedFDeriv_one_apply]

lemma d_zero (a b : ℕ) (p : Plane) : d a b (0 : Plane → E) p = 0 := by
  change d a b (fun _ => (0 : E)) p = 0
  simp [d, iteratedFDeriv_zero_fun]

lemma dc_zero (a b : ℕ) (z : ℂ × ℂ) : dc a b 0 z = 0 := by
  change dc a b (fun _ => 0) z = 0
  simp [dc, iteratedFDeriv_zero_fun]

lemma metric_zero : metric 0 = 0 := by
  funext p i
  fin_cases i <;> simp [metric, d_zero]

lemma variation_zero (v : Map4) : variation 0 v = 0 := by
  funext p i
  fin_cases i <;> simp [variation, d_zero]

lemma weight_pos (N : ℕ) (hN : 2 ≤ N) (p : Plane) : 0 < weight N p := by
  unfold weight
  have : 0 < N := by omega
  have := Real.cosh_pos p.1
  positivity

example : weight 2 (0,0) = 13122 := by norm_num [weight]

example {L₀ : ℕ} {N₀ : ℕ → ℕ} {F : Family} {j q : ℕ} {R : Operator j q}
    {D : ℝ} (h : denominatorBounds L₀ N₀ F R D)
    (L N : ℕ) (hL : L₀ ≤ L) (hN : N₀ L ≤ N) (h₂ : 2 ≤ N)
    (p : Plane) (s : Input q) (i : Fin 4) (k : Fin 3) :
    MvPolynomial.eval (jet j (F L N) p) (R.denominator s i k) ≠ 0 := by
  obtain ⟨c,hc,hden⟩ := h L hL
  apply abs_pos.mp
  exact lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos (weight_pos N h₂ p) (-D)))
    (hden N hN p s i k)

example : extendsMetric 4 (fun _ => 2) 0 0 := by
  refine ⟨1, 0, one_pos, differentiableOn_const _, ?_, ?_⟩
  · simp
  intro r
  refine ⟨1, one_pos, ?_⟩
  intro L hL N hN z hz a b hab
  rw [dc_zero, norm_zero, one_mul]
  exact (Real.rpow_pos_of_pos (weight_pos N hN _) _).le

example : mapBounds 4 (fun _ => 2) 0 0 := by
  intro L hL
  refine ⟨fun _ _ => contDiff_const, ?_⟩
  intro r hr
  refine ⟨1, one_pos, ?_⟩
  intro N hN p a b hab
  rw [Pi.zero_apply, Pi.zero_apply, d_zero, norm_zero, one_mul]
  exact (Real.rpow_pos_of_pos (weight_pos N hN _) _).le

example : defectBounds 4 (fun _ => 2) 0 0 := by
  intro m A hA
  refine ⟨4, le_rfl, 1, one_pos, 2, le_rfl, ?_⟩
  intro N hN p a b hab
  rw [Pi.zero_apply, Pi.zero_apply, metric_zero, sub_zero, d_zero, norm_zero, one_mul]
  exact (Real.rpow_pos_of_pos (weight_pos N hN _) _).le

example : corrected 4 (fun _ => 2) 0 0 := by
  intro A hA
  refine ⟨4, le_rfl, 1, one_pos, 2, le_rfl, ?_⟩
  intro N hN
  refine ⟨0, fun _ => analyticAt_const, metric_zero, ?_⟩
  intro p
  simpa [d_zero] using (Real.rpow_pos_of_pos (weight_pos N hN p) (-A)).le

def unitDenominators : Operator 1 0 := ⟨0, fun _ _ _ => 1⟩

example : denominatorBounds 4 (fun _ => 2) 0 unitDenominators 0 := by
  intro L hL
  refine ⟨1, one_pos, ?_⟩
  simp [unitDenominators]

example : ¬unitDenominators.isInverse := by
  intro h
  have he := h 0 (fun _ => 1) (0,0) contDiffAt_const contDiffAt_const (by simp [unitDenominators])
  rw [variation_zero] at he
  exact zero_ne_one he

end IndependentCorrection
