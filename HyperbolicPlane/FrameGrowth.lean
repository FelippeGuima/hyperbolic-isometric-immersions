import HyperbolicPlane.GramGrowth

/-! Derivative bounds for every parallel normal frame of the seed in §3. -/
noncomputable section
open scoped ContDiff Matrix
namespace HyperbolicPlane.Profiles

private theorem frame_dot_comm (v w : V 4) : dot v w = dot w v := dotProduct_comm _ _

private theorem frame_dot_smul (v : V 4) (a : ℝ) (w : V 4) :
    dot v (a • w) = a * dot v w := dotProduct_smul _ _ _

private theorem frame_dot_add (u v w : V 4) : dot u (v + w) = dot u v + dot u w :=
  dotProduct_add _ _ _

private theorem frame_dot_dual {u v w : V 4} (hu : dot w u = 0) (hv : dot w v = 0)
    (a b : ℝ) : dot w (dualCombination u v a b) = 0 := by
  simp [dualCombination, frame_dot_add, frame_dot_smul, hu, hv]

/-- The four pairings determine a vector. A tangent Gram solve and an orthonormal
normal expansion together give a right inverse for the square matrix of pairings. -/
private theorem frame_ext {s : Seed} {c : ℝ} {E : Frame} (hf : ParallelFrame s c E) (t : ℝ)
    {v w : V 4} (hy : dot (seedY s c t) v = dot (seedY s c t) w)
    (hc : dot (deriv (seedY s c) t) v = dot (deriv (seedY s c) t) w)
    (he : ∀ i, dot (E t i) v = dot (E t i) w) : v = w := by
  let y := seedY s c t
  let z := deriv (seedY s c) t
  let M : Matrix (Fin 4) (Fin 4) ℝ := ![y, z, E t 0, E t 1]
  have hyE (i : Fin 2) : dot y (E t i) = 0 := (frame_dot_comm ..).trans (hf.2 t i i).2.1
  have hzE (i : Fin 2) : dot z (E t i) = 0 := (frame_dot_comm ..).trans (hf.2 t i i).2.2.1
  obtain ⟨δ,hδ,hmargin⟩ := gramPair_curvature_uniform s
  have hn : (gramPair y z).det ≠ 0 := (hδ.trans_le (hmargin c t)).ne'
  have hs : Function.Surjective M.mulVec := by
    intro x
    let d := dualCombination y z (x 0) (x 1)
    obtain ⟨hyD,hzD⟩ := dualCombination_pairings y z (x 0) (x 1) hn
    have heD (i : Fin 2) : dot (E t i) d = 0 :=
      frame_dot_dual (hf.2 t i i).2.1 (hf.2 t i i).2.2.1 _ _
    refine ⟨d + x 2 • E t 0 + x 3 • E t 1, ?_⟩
    funext k
    change dot (M k) (d + x 2 • E t 0 + x 3 • E t 1) = _
    fin_cases k <;> dsimp only [M, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one]
    all_goals simp [frame_dot_add, frame_dot_smul, hyE, hzE, heD, (hf.2 t _ _).1, d, hyD, hzD]
  apply Matrix.mulVec_injective_of_isUnit (Matrix.mulVec_surjective_iff_isUnit.mp hs)
  funext k
  change dot (M k) v = dot (M k) w
  fin_cases k
  · exact hy
  · exact hc
  · exact he 0
  · exact he 1

/-- The two transported columns span the full subspace orthogonal to the seed and its
curvature. This also gives the coordinates of the first oscillation in the tube chart. -/
theorem lift_coordinates_of_normal {s : Seed} {c : ℝ} {E : Frame} (hf : ParallelFrame s c E) (t : ℝ)
    (v : V 4) (hY : dot (seedY s c t) v = 0) (hC : dot (deriv (seedY s c) t) v = 0) :
    liftVec E t (coordinates E t v) = v := by
  have hn (a : V 4) (ha : ∀ i, dot (E t i) a = 0) : dot a (liftVec E t (coordinates E t v)) = 0 := by
    have hb (i : Fin 2) : dot a (E t i) = 0 := (frame_dot_comm ..).trans (ha i)
    simp [liftVec,frame_dot_add,frame_dot_smul,hb]
  apply frame_ext hf t
  · exact (hn _ (fun i => (hf.2 t i i).2.1)).trans hY.symm
  · exact (hn _ (fun i => (hf.2 t i i).2.2.1)).trans hC.symm
  · intro i
    fin_cases i <;> simp [liftVec,coordinates,frame_dot_add,frame_dot_smul,(hf.2 t _ _).1]

private theorem differentiated_orthogonality {X Z : ℝ → V 4} (hX : ContDiff ℝ ∞ X)
    (hZ : ContDiff ℝ ∞ Z) (h : ∀ t, dot (X t) (Z t) = 0) (t : ℝ) :
    dot (deriv X t) (Z t) + dot (X t) (deriv Z t) = 0 := by
  have hd := dot_hasDeriv (hX.differentiable (by simp) t).hasDerivAt
    (hZ.differentiable (by simp) t).hasDerivAt
  rw [show (fun u => dot (X u) (Z u)) = fun _ => 0 from funext h] at hd
  exact hd.unique (hasDerivAt_const t 0)

/-- The projected connection equation in the tangent Gram dual coordinates.
The derivative of a parallel column is tangent, and its pairings with Y and Y'
are obtained by differentiating the two normality constraints. -/
private theorem parallel_column_deriv {s : Seed} {c : ℝ} {E : Frame} (hf : ParallelFrame s c E)
    (i : Fin 2) (t : ℝ) :
    deriv (fun u => E u i) t =
      -dot (E t i) (deriv (deriv (seedY s c)) t) •
        dualCombination (seedY s c t) (deriv (seedY s c) t) 0 1 := by
  let Y := seedY s c
  have hY := seedY_smooth s c
  have hC := (contDiff_infty_iff_deriv.mp hY).2
  have h₀ := differentiated_orthogonality (hf.1 i) hY (fun u => (hf.2 u i i).2.1) t
  have h₁ := differentiated_orthogonality (hf.1 i) hC (fun u => (hf.2 u i i).2.2.1) t
  obtain ⟨δ,hδ,hmargin⟩ := gramPair_curvature_uniform s
  obtain ⟨hdy,hdc⟩ := dualCombination_pairings (Y t) (deriv Y t) 0 1 (hδ.trans_le (hmargin c t)).ne'
  apply frame_ext hf t
  · rw [frame_dot_smul, hdy, mul_zero, frame_dot_comm]
    linarith [(hf.2 t i i).2.2.1]
  · rw [frame_dot_smul, hdc, mul_one, frame_dot_comm]
    linarith
  · intro j
    rw [(hf.2 t j i).2.2.2, frame_dot_smul, frame_dot_dual (hf.2 t j j).2.1 (hf.2 t j j).2.2.1,
      mul_zero]

theorem frame_component_bound {s : Seed} {c : ℝ} {E : Frame}
    (hf : ParallelFrame s c E) (t : ℝ) (i : Fin 2) (k : Fin 4) : ‖E t i k‖ ≤ 1 := by
  have hsq := Finset.single_le_sum (f := fun j => E t i j * E t i j)
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ k)
  change _ ≤ dot (E t i) (E t i) at hsq
  simp only [(hf.2 t i i).1, if_true] at hsq
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [sq_nonneg (E t i k + 1), sq_nonneg (E t i k - 1)]

/-- Differentiate a scalar pairing with the moving frame. Transposing its linear ODE
sends a bounded smooth test covector to another one, so induction reduces every jet
estimate to the zeroth-order bound on the orthonormal column. -/
private theorem frame_pairing_bounds {s : Seed} {c : ℝ} {E : Frame} (hc : 0 < c)
    (hf : ParallelFrame s c E) (i : Fin 2) (n : ℕ) (q : ℝ → V 4)
    (hq : ProfileGrowth 0 (fun _ (p : Plane) => q p.1)) :
    ∃ B > (0 : ℝ), ∀ cell t, belongs cell t →
      ‖iteratedDeriv n (fun u => dot (q u) (E u i)) t‖ ≤ B := by
  induction n generalizing q with
  | zero =>
    obtain ⟨B,hB,H⟩ := hq.jets []
    refine ⟨4*B,by positivity,fun cell t h => ?_⟩
    have hq₀ : ‖q t‖ ≤ B := by simpa [orderedJet] using H cell (t,0) h
    rw [iteratedDeriv_zero]
    calc
      ‖dot (q t) (E t i)‖ ≤ ∑ k, ‖q t k * E t i k‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin 4, B := by
        apply Finset.sum_le_sum
        intro k _
        rw [norm_mul]
        simpa using mul_le_mul ((norm_le_pi_norm (q t) k).trans hq₀)
          (frame_component_bound hf t i k) (norm_nonneg _) hB.le
      _ = _ := by simp
  | succ n ih =>
    let D (t : ℝ) := dualCombination (seedY s c t) (deriv (seedY s c) t) 0 1
    let C' := deriv (deriv (seedY s c))
    let r (t : ℝ) := deriv q t - dot (q t) (D t) • C' t
    have hqs : ContDiff ℝ ∞ q := (hq.smooth .center).comp
      (contDiff_id.prodMk contDiff_const : ContDiff ℝ ∞ (fun t : ℝ => (t, (0 : ℝ))))
    have hdt : dt (fun p : Plane => q p.1) = fun p => deriv q p.1 := by
      simpa [mixedD] using mixedD_timeLift hqs 1 0
    have hq' : ProfileGrowth 0 (fun _ (p : Plane) => deriv q p.1) := by
      simpa only [hdt] using hq.derivAxis 0
    have hD : ProfileGrowth 0 (fun _ (p : Plane) => D p.1) := (seed_gram_duals s hc 0 1).2
    have hC' : ProfileGrowth 0 (fun _ (p : Plane) => C' p.1) := by
      simpa [C', iteratedDeriv_succ] using seed_time_profile s c 2
    have hr : ProfileGrowth 0 (fun _ (p : Plane) => r p.1) := hq'.sub ((hq.dot hD).smul hC')
    have he : deriv (fun u => dot (q u) (E u i)) = fun u => dot (r u) (E u i) := by
      funext t
      rw [(dot_hasDeriv (hqs.differentiable (by simp) t).hasDerivAt
        ((hf.1 i).differentiable (by simp) t).hasDerivAt).deriv, parallel_column_deriv hf,
        frame_dot_smul]
      change dot (deriv q t) (E t i) + -dot (E t i) (C' t) * dot (q t) (D t) =
        (deriv q t - dot (q t) (D t) • C' t) ⬝ᵥ E t i
      rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, frame_dot_comm (E t i) (C' t)]
      change _ = dot (deriv q t) (E t i) - dot (q t) (D t) * dot (C' t) (E t i)
      ring
    rw [iteratedDeriv_succ', he]
    exact ih r hr

/-- Every parallel orthonormal frame of the seed normal plane has uniformly bounded
derivatives of all orders, on all cells at both ends of the time axis. -/
theorem parallel_frame_growth (s : Seed) {c : ℝ} {E : Frame} (hc : 0 < c)
    (hf : ParallelFrame s c E) (i : Fin 2) :
    ProfileGrowth 0 (fun _ (p : Plane) => E p.1 i) := by
  apply ProfileGrowth.pi (fun _ => (hf.1 i).comp contDiff_fst)
  intro k
  apply ProfileGrowth.timeLift (f := fun _ t => E t i k) (fun _ => contDiff_pi.mp (hf.1 i) k)
  intro n
  have he (t : ℝ) : dot (Pi.single k 1) (E t i) = E t i k := by
    change Pi.single k (1 : ℝ) ⬝ᵥ E t i = _
    simp
  simpa only [he, zpow_zero, mul_one] using
    frame_pairing_bounds hc hf i n (fun _ => Pi.single k 1) (ProfileGrowth.const _)

end HyperbolicPlane.Profiles
