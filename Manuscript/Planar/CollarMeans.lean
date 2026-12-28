import Manuscript.Planar.Collars
import HyperbolicPlane.Pairings

/-! The zero-mean conditions in the collar induction follow from the two actual linear solves. -/
noncomputable section
open scoped Interval Matrix
namespace HyperbolicPlane.Profiles.Planar.CollarRecursion

theorem mean_add {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : ℝ → X}
    (hf : Continuous f) (hg : Continuous g) :
    mean (fun u => f u + g u) = mean f + mean g := by
  simp only [mean, intervalIntegral.integral_add (hf.intervalIntegrable ..) (hg.intervalIntegrable ..),
    smul_add]

private theorem mean_neg' (f : ℝ → ℝ) : mean (fun u => -f u) = -mean f := by simp [mean]

private theorem dot_add_right (v w x : V 4) : dot v (w+x) = dot v w + dot v x := by
  simp [dot, mul_add, Finset.sum_add_distrib]

private def dotLeftCLM (w : V 4) : V 4 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun v => dot v w
    map_add' := by intro x y; simp [dot, add_mul, Finset.sum_add_distrib]
    map_smul' := by intro r x; simp [dot, Finset.mul_sum, mul_assoc] }

private theorem mean_dot_left {f : ℝ → V 4} (hf : Continuous f) (v : V 4) :
    mean (fun u => dot (f u) v) = dot (mean f) v := by
  let d := dotLeftCLM v
  change mean (fun u => d (f u)) = d (mean f)
  unfold mean
  rw [d.intervalIntegral_comp_comm (hf.intervalIntegrable ..), map_smul]

private theorem tx_withSlow (g : Geometry) (a : Coefficients) (i : ℕ) (p : Plane) :
    txSum (withSlow g a i) i p = txSum a i p := by
  unfold txSum
  apply Finset.sum_congr rfl
  intro j hj
  have hn := (Finset.mem_Ico.mp hj).2.ne
  simp only [y,x,Function.update_of_ne hn]

/-- The mixed forcing in (3.12) is centered by the actual slow update from (3.11). -/
theorem updated_h_mean_zero (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (a : Coefficients) (i : ℕ) (t : ℝ)
    (hX : Continuous (fullX g t))
    (hB : Continuous (fun u : ℝ => dot (fullX g t u) (dt (a.U i) (t,u)) + txSum a i (t,u))) :
    mean (fun u => h g (withSlow g a i) i (t,u)) = 0 := by
  let m := nextSlow g a i t
  let B := fun u : ℝ => dot (fullX g t u) (dt (a.U i) (t,u)) + txSum a i (t,u)
  have hV : Continuous (velocity g t) := by
    have he : velocity g t = fun u => fullX g t u - splitD g t := by funext u; simp [fullX]
    rw [he]; exact hX.sub continuous_const
  have hx : mean (fullX g t) = g.c • e₁ := by
    change mean (fun u => splitD g t + velocity g t u) = _
    rw [mean_add (f := fun _ => splitD g t) continuous_const hV, mean_const, mean_velocity_all_switches hg t]
    simp [splitD]
  have hh (u : ℝ) : h g (withSlow g a i) i (t,u) = -(dot (fullX g t u) m + B u) := by
    simp only [h,y,withSlow,Function.update_self, tx_withSlow, dot_add_right, B, m]
    ring
  have hm := (nextSlow_pairings g a i t hg.2.1 hg.2.2.1).2
  rw [funext hh, mean_neg', mean_add (f := fun u => dot (fullX g t u) m) (g := B)
    ((dotLeftCLM m).continuous.comp hX) hB, mean_dot_left hX, hx]
  change -(dot (g.c • e₁) (nextSlow g a i t) + mean _) = 0
  rw [hm]; ring

/-- The normal forcing is centered by the averaged inverse projector. -/
theorem updated_J_mean_zero (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (a : Coefficients) (i : ℕ) (t : ℝ)
    (hq : Continuous (fun u : ℝ => q g a i (t,u))) :
    mean (fun u => J g a i (t,u)) = 0 :=
  projected_angular_mean_zero hg t _ hq

end HyperbolicPlane.Profiles.Planar.CollarRecursion
