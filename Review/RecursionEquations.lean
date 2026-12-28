import Review.RecursionArrays

/-! Both scalar equations for each mean, and all the pointwise and
integral conditions on the following oscillation. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Filter Set Topology
open scoped ContDiff Real RealInnerProductSpace Matrix
open HyperbolicPlane.Profiles
open HyperbolicPlane.Profiles.Planar
namespace IndependentInverse.Recursion
variable {c Ω : ℝ} {χ root : ℝ → ℝ} {b L i N : ℕ} {t : ℝ}



open private final_pairings final_slow_mean from Manuscript.Planar.MetricCancellation

theorem final_second (g : Planar.Geometry) (hg : Planar.Admissible g.seed g.speed g.c g.E)
    (n L : ℕ) (hL : n+1 ≤ L) (t : ℝ) :
    let a := Planar.coefficients g L
    g.c * a.m (n+1) t 0 = -mean (fun u => dot (Planar.fullX g t u) (dt (a.U (n+1)) (t,u)) +
      txSum a (n+1) (t,u)) := by
  dsimp only
  have hn : n ≤ L := by omega
  rw [slow_stable g hL le_rfl,oscillation_stable g hn le_rfl,(sums_stable g hn le_rfl).2.1]
  have he (v : Vec 4) : dot (g.c • HyperbolicPlane.Profiles.e₁) v = g.c * v 0 := by
    simp [dot,Fin.sum_univ_four,HyperbolicPlane.Profiles.e₁]
  simp only [Planar.coefficients,Function.update_self]
  rw [← he]
  exact (nextSlow_pairings g (Planar.coefficients g n) (n+1) t hg.2.1 hg.2.2.1).2

theorem means (h : fixedData c χ root) (hΩ : 0 < Ω) (ht : onStrip b t)
    (hi : 1 ≤ i) (hL : i ≤ L) :
    meanEquations c (V c χ root Ω b) (array h Ω L b) i t := by
  cases i with
  | zero => omega
  | succ n =>
    have he (θ : ℝ) := array_sums h hΩ L (n+1) ht θ
    have he₁ (θ : ℝ) := (he θ).1
    have he₂ (θ : ℝ) := (he θ).2.1
    have hm : (array h Ω L b).m (n+1) t =
        toSpace ((Planar.coefficients (geom h Ω b t) L).m (n+1) t) := rfl
    unfold meanEquations
    simp only [he₁,he₂,x_initial h hΩ L ht,Dt_array h hΩ L (n+1) ht,
      Y_seed h Ω b t,hm,as_dot]
    exact ⟨final_slow_mean _ (good h hΩ b t) n L hL t,
      final_second _ (good h hΩ b t) n L hL t⟩

theorem next_condition (h : fixedData c χ root) (hΩ : 0 < Ω) (ht : onStrip b t)
    (hi : 1 ≤ i) (hL : i ≤ L) :
    nextProfile c (V c χ root Ω b) (array h Ω L b) i t := by
  cases i with
  | zero => omega
  | succ n =>
    let g := geom h Ω b t
    have hg : Planar.Admissible g.seed g.speed g.c g.E := good h hΩ b t
    have he₁ (θ : ℝ) := (array_sums h hΩ L (n+2) ht θ).1
    have he₂ (θ : ℝ) := (array_sums h hΩ L (n+1) ht θ).2.1
    have he₃ (θ : ℝ) := (array_sums h hΩ L (n+1) ht θ).2.2
    obtain ⟨u,hu,hu',hm,hn⟩ := normal_final hg hi hL t
    refine ⟨u,hu,hu',?_,?_⟩
    · simp only [he₃,Dx_array h hΩ L (n+2) ht,← velocity_agrees h hΩ ht]
      exact hm
    intro θ
    obtain ⟨hdx,hdt,_⟩ := final_pairings g hg n L hL t θ
    refine ⟨?_,?_,?_⟩
    · rw [he₂,Y_seed h Ω b t,Dx_array h hΩ L (n+2) ht,x_initial h hΩ L ht,
        y_array h hΩ L ht hi,as_dot,as_dot]
      exact hdx
    · simp only [he₁,Y_seed h Ω b t,Dt_array h hΩ L (n+2) ht,as_dot]
      exact hdt
    · simp only [he₃,Dx_array h hΩ L (n+2) ht,← velocity_agrees h hΩ ht]
      exact hn θ

end IndependentInverse.Recursion
