import HyperbolicPlane.TubeCollision
import HyperbolicPlane.TubeSlowBounds

/-! Derivative variation of the actual tube chart on the larger slab in §4. -/
noncomputable section
open scoped ContDiff
namespace HyperbolicPlane.Profiles

private theorem frame_jet_bound (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (j : ℕ) :
    ∃ C > (0:ℝ), ∀ t i, ‖iteratedDeriv j (fun u => g.E u i) t‖ ≤ C := by
  have h (i : Fin 2) : ∃ B > (0:ℝ), ∀ t, ‖iteratedDeriv j (fun u => g.E u i) t‖ ≤ B := by
    obtain ⟨B,hB,H⟩ := (parallel_frame_growth g.seed hg.2.1 hg.2.2.2.1 i).mixed j 0
    refine ⟨B,hB,fun t => ?_⟩
    have he := H (cellAt t) (t,0) (cellAt_spec t)
    rw [mixedD_timeLift (hg.2.2.2.1.1 i) j 0] at he
    simpa using he
  choose B hB H using h
  exact ⟨∑ i, B i,Finset.sum_pos (fun _ _ => hB _) Finset.univ_nonempty,fun t i =>
    (H i t).trans (Finset.single_le_sum (f := B) (fun i _ => (hB i).le) (Finset.mem_univ i))⟩

private theorem deriv_bound_difference {F : ℝ → V 4} (hF : Differentiable ℝ F) {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ t, ‖deriv F t‖ ≤ C) (t u : ℝ) : ‖F t-F u‖ ≤ C*|t-u| := by
  have hl := lipschitzWith_of_nnnorm_deriv_le (C := ⟨C,hC⟩) hF (fun t => (show ‖deriv F t‖ ≤ C from hb t))
  exact hl.dist_le_mul t u

private def chartColumn (g : Geometry) (L N : ℕ) (p : V 4) : Fin 4 → V 4 :=
  ![deriv (slowCurve g.seed g.speed g.c g.E L N) (p 0) +
      p 2 • deriv (fun t => g.E t 0) (p 0) + p 3 • deriv (fun t => g.E t 1) (p 0),
    g.c • e₁, g.E (p 0) 0, g.E (p 0) 1]

private theorem tubeChart_columns (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (L N : ℕ) (p v : V 4) : fderiv ℝ (tubeChart g L N) p v = ∑ i, v i • chartColumn g L N p i := by
  rw [tubeChart_derivative g hg]
  ext k
  simp [Fin.sum_univ_four,chartColumn,tubeColumns,liftVec]
  ring

private theorem bounded_column_variation (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) :
    ∃ M > (0:ℝ), ∀ L ≥ 2, ∃ N₀ ≥ 1, ∀ N ≥ N₀, ∀ p q : V 4, |p 2| ≤ 1 → |p 3| ≤ 1 →
      ∀ i, ‖chartColumn g L N p i-chartColumn g L N q i‖ ≤ M*‖p-q‖ := by
  obtain ⟨A,hA,h⟩ := slow_velocity_jet_bound g hg 1
  obtain ⟨B,hB,b⟩ := frame_jet_bound g hg 1
  obtain ⟨C,hC,c⟩ := frame_jet_bound g hg 2
  let M := A+2*(B+C)+B
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨M,hM,fun L hL => ?_⟩
  obtain ⟨n,hn,hΓ⟩ := h L hL
  refine ⟨n,hn,fun N hN p q hp₂ hp₃ => ?_⟩
  let Γ := slowCurve g.seed g.speed g.c g.E L N
  let E := fun i t => g.E t i
  let d := ‖p-q‖
  have hd : 0 ≤ d := norm_nonneg _
  have hc (i : Fin 4) : |p i-q i| ≤ d := norm_le_pi_norm (p-q) i
  have hb (i t) : ‖deriv (E i) t‖ ≤ B := by simpa [E] using b t i
  have hdiff (i : Fin 2) : ‖E i (p 0)-E i (q 0)‖ ≤ B*d :=
    (deriv_bound_difference ((hg.2.2.2.1.1 i).differentiable (by simp)) hB.le (hb i) _ _).trans
      (mul_le_mul_of_nonneg_left (hc 0) hB.le)
  have hD (i : Fin 2) : ‖deriv (E i) (p 0)-deriv (E i) (q 0)‖ ≤ C*d := by
    have he (t : ℝ) : ‖deriv (deriv (E i)) t‖ ≤ C := by simpa [E,iteratedDeriv_succ] using c t i
    exact (deriv_bound_difference ((contDiff_infty_iff_deriv.mp (hg.2.2.2.1.1 i)).2.differentiable (by simp))
      hC.le he _ _).trans (mul_le_mul_of_nonneg_left (hc 0) hC.le)
  have hG : ‖deriv Γ (p 0)-deriv Γ (q 0)‖ ≤ A*d :=
    (deriv_bound_difference ((contDiff_infty_iff_deriv.mp (slowCurve_smooth g hg L N)).2.differentiable (by simp))
      hA.le (fun t => by simpa using hΓ N hN t) _ _).trans (mul_le_mul_of_nonneg_left (hc 0) hA.le)
  have hw (k : Fin 4) (i : Fin 2) (hk : |p k| ≤ 1) :
      ‖p k • deriv (E i) (p 0)-q k • deriv (E i) (q 0)‖ ≤ (B+C)*d := by
    let P := deriv (E i) (p 0)
    let Q := deriv (E i) (q 0)
    change ‖p k • P - q k • Q‖ ≤ _
    rw [show p k • P-q k • Q = p k • (P-Q)+(p k-q k) • Q by rw [smul_sub,sub_smul]; abel]
    have h₁ := mul_le_mul hk (hD i) (norm_nonneg _) zero_le_one
    have h₂ := mul_le_mul (hc k) (hb i (q 0)) (norm_nonneg _) hd
    calc
      _ ≤ ‖p k • (P-Q)‖ + ‖(p k-q k) • Q‖ := norm_add_le ..
      _ ≤ _ := by rw [norm_smul,norm_smul]; change |p k| * ‖P-Q‖ + |p k-q k| * ‖Q‖ ≤ _; linarith only [h₁,h₂]
  intro i
  fin_cases i
  · change ‖(deriv Γ (p 0)+p 2 • deriv (E 0) (p 0)+p 3 • deriv (E 1) (p 0)) -
        (deriv Γ (q 0)+q 2 • deriv (E 0) (q 0)+q 3 • deriv (E 1) (q 0))‖ ≤ _
    rw [add_sub_add_comm,add_sub_add_comm]
    exact (norm_add_le ..).trans ((add_le_add ((norm_add_le ..).trans (add_le_add hG (hw 2 0 hp₂))) (hw 3 1 hp₃)).trans
      (by dsimp [M]; linarith [mul_nonneg hB.le hd]))
  · change ‖g.c • e₁-g.c • e₁‖ ≤ _; rw [sub_self,norm_zero]; exact mul_nonneg hM.le hd
  · exact (hdiff 0).trans (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) hd)
  · exact (hdiff 1).trans (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) hd)

/-- Uniform first-derivative variation on the larger slab in the proof of Proposition 4.1.
The estimate only requires the displacement at the first point to be in that slab. -/
theorem tubeChart_derivative_variation (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) :
    ∃ C > (0:ℝ), ∀ L ≥ 2, ∃ N₀ ≥ 1, ∀ N ≥ N₀, ∀ p q : V 4, |p 2| ≤ 1 → |p 3| ≤ 1 →
    ‖fderiv ℝ (tubeChart g L N) p - fderiv ℝ (tubeChart g L N) q‖ ≤ C * ‖p-q‖ := by
  obtain ⟨M,hM,h⟩ := bounded_column_variation g hg
  refine ⟨4*M,by positivity,fun L hL => ?_⟩
  obtain ⟨n,hn,H⟩ := h L hL
  refine ⟨n,hn,fun N hN p q hp hq => ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)⟩
  rw [ContinuousLinearMap.sub_apply,tubeChart_columns g hg,tubeChart_columns g hg,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, ‖v i • chartColumn g L N p i-v i • chartColumn g L N q i‖ := norm_sum_le ..
    _ ≤ ∑ _ : Fin 4, ‖v‖*(M*‖p-q‖) := Finset.sum_le_sum fun i _ => by
      rw [← smul_sub,norm_smul]
      exact mul_le_mul (norm_le_pi_norm v i) (H N hN p q hp hq i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

end HyperbolicPlane.Profiles
