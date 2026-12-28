import HyperbolicSpace.Limits
import HyperbolicSpace.Quadratic

/-! Smooth convergence of the corrections and passage to the limit in
the three coefficients of the induced metric. -/

noncomputable section
open scoped ContDiff Matrix Topology
open Filter

namespace HyperbolicSpace.Annulus

variable {A : ℝ} {C : ℕ → ℝ} {V : ℕ → Surface} {J : Surface} {G : Tensor}

/-- The series is taken separately in each of the four coordinates. -/
theorem smooth_series (hc : Summable C) (hv : ∀ n, SurfaceControl A (C n) (V n)) :
    ContDiff ℝ ∞ (fun p i => ∑' n, V n p i) := by
  apply contDiff_pi.mpr
  intro i
  have h (n : ℕ) : Control A (C n) (fun x => V n x i) := hv n i [] (by decide)
  exact (control_tsum hc h).smooth

private theorem tendsto_dot {U W : ℕ → Vec} {u w : Vec}
    (hu : ∀ i, Tendsto (fun n => U n i) atTop (𝓝 (u i)))
    (hw : ∀ i, Tendsto (fun n => W n i) atTop (𝓝 (w i))) :
    Tendsto (fun n => U n ⬝ᵥ W n) atTop (𝓝 (u ⬝ᵥ w)) := by
  unfold dotProduct
  exact tendsto_finset_sum _ (fun i _ => (hu i).mul (hw i))

/-- First derivatives converge componentwise. Thus the metric of the
smooth limit agrees with any prescribed pointwise limit of the metrics. -/
theorem metric_limit (hJ : ContDiff ℝ ∞ J) (hc : Summable C)
    (hv : ∀ n, SurfaceControl A (C n) (V n))
    (h : ∀ i p, Tendsto (fun n : ℕ => metric (J + ∑ k ∈ Finset.range n, V k) i p)
      atTop (𝓝 (G i p))) :
    metric (J + fun p i => ∑' n, V n p i) = G := by
  let F (n : ℕ) : Surface := J + ∑ k ∈ Finset.range n, V k
  let H : Surface := J + fun p i => ∑' n, V n p i
  have h₀ : F 0 = J := by simp [F]
  have hs (n : ℕ) : F (n + 1) = F n + V n := by simp [F, Finset.sum_range_succ, add_assoc]
  have hf (n : ℕ) : ContDiff ℝ ∞ (F n) := by
    induction n with
    | zero => rw [h₀]; exact hJ
    | succ n ih => rw [hs]; exact ih.add (hv n).smooth
  have hH : ContDiff ℝ ∞ H := hJ.add (smooth_series hc hv)
  funext j p
  have hd (i : Fin 4) (b : Bool) :
      Tendsto (fun n => diff b (fun x => F n x i) p) atTop
        (𝓝 (diff b (fun x => H x i) p)) := by
    have hv' (k : ℕ) : Control A (C k) (fun x => V k x i) := hv k i [] (by decide)
    have hpart (n : ℕ) : diff b (fun x => F n x i) p =
        diff b (fun x => J x i) p + ∑ k ∈ Finset.range n, pd [b] (fun x => V k x i) p := by
      induction n with
      | zero => simp [h₀]
      | succ n ih =>
        have he : (fun x => F (n + 1) x i) = (fun x => F n x i) + (fun x => V n x i) := by
          rw [hs]; rfl
        rw [he, diff_add (contDiff_pi.mp (hf n) i) (hv' n).smooth, Pi.add_apply,
          ih, Finset.sum_range_succ, add_assoc]
        rfl
    have hlim : diff b (fun x => H x i) p =
        diff b (fun x => J x i) p + ∑' k, pd [b] (fun x => V k x i) p := by
      change diff b ((fun x => J x i) + (fun x => ∑' k, V k x i)) p = _
      rw [diff_add (contDiff_pi.mp hJ i) (control_tsum hc hv').smooth, Pi.add_apply]
      exact congrArg (diff b (fun x => J x i) p + ·) (pd_tsum hc hv' [b] p)
    simp_rw [hpart, hlim]
    exact tendsto_const_nhds.add (summable_pd hc hv' [b] p).hasSum.tendsto_sum_nat
  have hu (i : Fin 4) : Tendsto (fun n => du (F n) p i) atTop (𝓝 (du H p i)) := by
    simp_rw [fun n => du_apply (hf n) p i, du_apply hH p i]
    exact hd i false
  have ha (i : Fin 4) : Tendsto (fun n => da (F n) p i) atTop (𝓝 (da H p i)) := by
    simp_rw [fun n => da_apply (hf n) p i, da_apply hH p i]
    exact hd i true
  suffices hmetric : Tendsto (fun n => metric (F n) j p) atTop (𝓝 (metric H j p)) from
    tendsto_nhds_unique hmetric (h j p)
  fin_cases j
  · exact tendsto_dot hu hu
  · exact tendsto_dot hu ha
  · exact tendsto_dot ha ha

end HyperbolicSpace.Annulus
