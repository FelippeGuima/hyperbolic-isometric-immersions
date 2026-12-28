import Manuscript.Planar.OscillationPairings
import Manuscript.Planar.Truncations

/-! Cancellation of the coefficients of the metric in the finite velocity polynomials (§3.2). -/
noncomputable section
namespace HyperbolicPlane.Profiles.Planar
open CollarRecursion

private theorem step_sums (g : Geometry) (n L : ℕ) (hL : n+1 ≤ L) :
    let a := coefficients g L
    let b := withSlow g (coefficients g n) (n+1)
    y a (n+1) = y b (n+1) ∧ ttSum a (n+2) = ttSum b (n+2) ∧
      txSum a (n+1) = txSum b (n+1) ∧ xxSum a (n+1) = xxSum b (n+1) := by
  let a := coefficients g L
  let b := withSlow g (coefficients g n) (n+1)
  have hab := step_prefix g n hL
  have hy (j : ℕ) (hj : j ≤ n+1) : y a j = y b j := by
    funext p; unfold y; rw [hab.1 j hj,hab.2 j hj]
  have hx (j : ℕ) (hj : j ≤ n) : x a j = x b j := by
    unfold x; rw [hab.2 (j+1) (by omega)]
  refine ⟨hy _ le_rfl, ?_, ?_, ?_⟩
  · funext p
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hj
    rw [hy j (by omega), hy (n+2-j) (by omega)]
  · funext p
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hj
    rw [hy j (by omega), hx (n+1-j) (by omega)]
  · funext p
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hj
    rw [hx j (by omega), hx (n+1-j) (by omega)]

private theorem final_pairings (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (n L : ℕ) (hL : n+1 ≤ L) (t u : ℝ) :
    let a := coefficients g L
    dot (seedY g.seed g.c t) (x a (n+1) (t,u)) =
      -dot (fullX g t u) (y a (n+1) (t,u)) - txSum a (n+1) (t,u) ∧
    dot (seedY g.seed g.c t) (dt (a.U (n+2)) (t,u)) =
      -(ttSum a (n+2) (t,u) - mean (fun v => ttSum a (n+2) (t,v)))/2 ∧
    dot (fullX g t u) (x a (n+1) (t,u)) = -xxSum a (n+1) (t,u)/2 := by
  obtain ⟨hy,htt,htx,hxx⟩ := step_sums g n L hL
  have hu := oscillation_stable g hL (show n+2 ≤ n+1+1 by omega)
  dsimp only [x]
  rw [hu, hy, htt, htx, hxx]
  exact coefficients_step_pairings g hg n t u

private theorem final_slow_mean (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (n L : ℕ) (hL : n+1 ≤ L) (t : ℝ) :
    2*dot (seedY g.seed g.c t) ((coefficients g L).m (n+1) t) =
      -mean (fun u => ttSum (coefficients g L) (n+1) (t,u)) := by
  rw [slow_stable g hL (le_refl (n+1)), (sums_stable g (by omega : n ≤ L) (le_refl (n+1))).1]
  simp only [coefficients, Function.update_self]
  exact (nextSlow_pairings g (coefficients g n) (n+1) t hg.2.1 hg.2.2.1).1

/-- In the actual truncated arrays the tt coefficient vanishes through degree L and both
the mixed and xx coefficients vanish through degree L−1. -/
theorem metric_coefficients_cancel (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (L i : ℕ) (hi : 1 ≤ i) (hiL : i ≤ L) (t u : ℝ) :
    let a := coefficients g L
    2*dot (seedY g.seed g.c t) (y a i (t,u)) + ttSum a i (t,u) = 0 ∧
    (i < L → (dot (seedY g.seed g.c t) (x a i (t,u)) +
      dot (fullX g t u) (y a i (t,u)) + txSum a i (t,u) = 0) ∧
      2*dot (fullX g t u) (x a i (t,u)) + xxSum a i (t,u) = 0) := by
  cases i with
  | zero => omega
  | succ n =>
    let a := coefficients g L
    let Y := seedY g.seed g.c t
    have hm := final_slow_mean g hg n L hiL t
    have hu : dot Y (dt (a.U (n+1)) (t,u)) =
        -(ttSum a (n+1) (t,u) - mean (fun v => ttSum a (n+1) (t,v)))/2 := by
      cases n with
      | zero =>
        rw [(first_velocity_pairings g hg L t u).1]
        simp [ttSum,mean_const]
      | succ k => exact (final_pairings g hg k L (by omega) t u).2.1
    constructor
    · have hadd (v w : V 4) : dot Y (v+w) = dot Y v + dot Y w := by simp [dot,mul_add,Finset.sum_add_distrib]
      change 2*dot Y (a.m (n+1) t + dt (a.U (n+1)) (t,u)) + ttSum a (n+1) (t,u) = 0
      change 2*dot Y (a.m (n+1) t) = -mean (fun v => ttSum a (n+1) (t,v)) at hm
      rw [hadd,hu]; linarith
    · intro _
      have h := final_pairings g hg n L hiL t u
      exact ⟨by linarith only [h.1], by linarith only [h.2.2]⟩

end HyperbolicPlane.Profiles.Planar
