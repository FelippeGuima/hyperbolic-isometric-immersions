import HyperbolicSpace.Definitions
import HyperbolicPlane.Operators

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! The weighted complex neighborhoods and the Cauchy estimate (6.9). -/

noncomputable section

namespace HyperbolicPlane

open Metric Set

/-- One uniform choice of the manuscript's radius constant. -/
def weightedDiskConstant (b : ℝ) : ℝ := (2 + 8*b)⁻¹

private theorem weight_one_le {N : ℕ} (hN : 1 ≤ N) (x : ℝ) : 1 ≤ weight N x := by
  have h : 1 ≤ 2 + Real.cosh x := by linarith [Real.cosh_pos x, Real.one_le_cosh x]
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hN) (one_le_pow₀ h)

theorem abs_log_weight_sub_le {N : ℕ} (hN : 1 ≤ N) (x y : ℝ) :
    |Real.log (weight N y) - Real.log (weight N x)| ≤ 8 * |y-x| := by
  let f (v : ℝ) := Real.log (2 + Real.cosh v)
  have hpos (v : ℝ) : 0 < 2 + Real.cosh v := by linarith [Real.cosh_pos v]
  have hd (v : ℝ) : HasDerivAt f (Real.sinh v / (2 + Real.cosh v)) v := by
    simpa [f] using (((Real.hasDerivAt_cosh v).const_add 2).log (hpos v).ne')
  have hb (v : ℝ) : ‖deriv f v‖ ≤ 1 := by
    rw [(hd v).deriv, Real.norm_eq_abs, abs_div, abs_of_pos (hpos v)]
    apply (div_le_one (hpos v)).2
    rw [Real.abs_sinh, ← Real.cosh_abs v]
    linarith [Real.sinh_lt_cosh |v|]
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (s := Set.univ)
    (fun v _ ↦ (hd v).differentiableAt) (fun v _ ↦ hb v) convex_univ (Set.mem_univ x) (Set.mem_univ y)
  simp only [Real.norm_eq_abs, one_mul] at h
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  simp only [weight, Real.log_mul hN' (pow_pos (hpos _) 8).ne', Real.log_pow, Nat.cast_ofNat]
  rw [show Real.log (N:ℝ) + 8 * Real.log (2 + Real.cosh y) - (Real.log (N:ℝ) + 8 * Real.log (2 + Real.cosh x)) =
    8 * (f y - f x) by dsimp [f]; ring, abs_mul]
  norm_num
  linarith

/-- Transport a weight of either sign across a closed polydisk. -/
theorem weight_rpow_le_mul_exp {N : ℕ} (hN : 1 ≤ N) (e : ℝ) {z w : ℂ × ℂ}
    {R : ℝ} (hw : w ∈ closedBall z R) :
    weight N w.1.re ^ e ≤ weight N z.1.re ^ e * Real.exp (8*R*|e|) := by
  have hdist := (le_max_left (dist w.1 z.1) (dist w.2 z.2)).trans (mem_closedBall.mp hw)
  have hre : |w.1.re - z.1.re| ≤ R := (Complex.abs_re_le_norm (w.1 - z.1)).trans hdist
  have hlog := abs_log_weight_sub_le hN z.1.re w.1.re
  have hh := mul_le_mul_of_nonneg_right (hlog.trans (by linarith : 8 * |w.1.re-z.1.re| ≤ 8*R)) (abs_nonneg e)
  rw [← abs_mul] at hh
  have hh' := (le_abs_self _).trans hh
  rw [Real.rpow_def_of_pos (zero_lt_one.trans_le (weight_one_le hN _)),
      Real.rpow_def_of_pos (zero_lt_one.trans_le (weight_one_le hN _)), ← Real.exp_add, Real.exp_le_exp]
  linarith only [show Real.log (weight N w.1.re) * e - Real.log (weight N z.1.re) * e ≤ 8*R*|e| by
    simpa [sub_mul] using hh']

theorem weightedDiskConstant_pos {b : ℝ} (hb : 0 ≤ b) : 0 < weightedDiskConstant b := by
  unfold weightedDiskConstant
  positivity

/-- The product norm on ℂ × ℂ makes this closed ball exactly the closed polydisk. -/
theorem weighted_closedBall_subset {N : ℕ} (hN : 1 ≤ N) {b s' s : ℝ}
    (hb : 0 ≤ b) (hs' : 1/2 ≤ s') (hgap : s' < s) (hs : s ≤ 1)
    {z : ℂ × ℂ} (hz : z ∈ weightedDomain N b s') :
    closedBall z (weightedDiskConstant b * (s-s') * weight N z.1.re ^ (-b)) ⊆
      weightedDomain N b s := by
  let A := weight N z.1.re ^ (-b)
  let R := weightedDiskConstant b * (s-s') * A
  have hA : 0 < A := Real.rpow_pos_of_pos (zero_lt_one.trans_le (weight_one_le hN _)) _
  have hA1 : A ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (weight_one_le hN _) (neg_nonpos.mpr hb)
  have hR : 0 < R := mul_pos (mul_pos (weightedDiskConstant_pos hb) (sub_pos.mpr hgap)) hA
  have heq : (2+8*b)*R = (s-s')*A := by
    dsimp [R, weightedDiskConstant]
    field_simp [show 2+8*b ≠ 0 by positivity]
  intro w hw
  change w ∈ closedBall z R at hw
  have hcoord := (max_le_iff.mp (mem_closedBall.mp hw : max (dist w.1 z.1) (dist w.2 z.2) ≤ R))
  have him (u v : ℂ) (h : dist u v ≤ R) : |u.im| ≤ |v.im| + R := by
    have hh := (Complex.abs_im_le_norm (u-v)).trans h
    calc |u.im| = |v.im + (u.im-v.im)| := by ring_nf
         _ ≤ |v.im| + |u.im-v.im| := abs_add_le _ _
         _ ≤ _ := add_le_add_left hh _
  have hi : max |w.1.im| |w.2.im| < s'*A + R :=
    max_lt (by linarith [(him _ _ hcoord.1), (lt_of_le_of_lt (le_max_left _ _) hz : |z.1.im| < s'*A)])
      (by linarith [(him _ _ hcoord.2), (lt_of_le_of_lt (le_max_right _ _) hz : |z.2.im| < s'*A)])
  have hrev : z ∈ closedBall w R := by simpa [mem_closedBall, dist_comm] using hw
  have hwgt := weight_rpow_le_mul_exp hN (-b) hrev
  rw [abs_neg, abs_of_nonneg hb] at hwgt
  have hlower : A * Real.exp (-(8*R*b)) ≤ weight N w.1.re ^ (-b) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    exact hwgt
  have hsa : s*A ≤ 1 := mul_le_one₀ hs hA.le hA1
  have hsmall := mul_le_mul_of_nonneg_right hsa (mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (8:ℝ)) hR.le) hb)
  have hexp := Real.add_one_le_exp (-(8*R*b))
  have hsp : 0 ≤ s := by linarith
  have hwidth := mul_le_mul_of_nonneg_left hexp (mul_nonneg hsp hA.le)
  have htransport := mul_le_mul_of_nonneg_left hlower hsp
  change max |w.1.im| |w.2.im| < s * weight N w.1.re ^ (-b)
  exact hi.trans_le (by nlinarith only [hsmall, hwidth, htransport, heq, hR.le])

private abbrev coordinateJet (axes : List (Fin 2)) (u : ℂ × ℂ → ℂ) : ℂ × ℂ → ℂ :=
  axes.foldr partialD u

private theorem coordinateJet_analyticAt (axes : List (Fin 2)) {u : ℂ × ℂ → ℂ}
    {z : ℂ × ℂ} (hu : AnalyticAt ℂ u z) : AnalyticAt ℂ (coordinateJet axes u) z := by
  induction axes with
  | nil => exact hu
  | cons a l ih =>
    exact ((ContinuousLinearMap.apply ℂ ℂ (if a = 0 then (1,0) else (0,1) : ℂ × ℂ)).analyticAt _).comp ih.fderiv

/-- The project's Fréchet coordinate partial is the derivative of the restricted
one-variable analytic function at the origin of the coordinate line. -/
theorem partialD_eq_deriv_coordinateLine (a : Fin 2) {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hu : AnalyticAt ℂ u z) :
    partialD a u z = deriv (fun w : ℂ ↦ u (z + w • (if a = 0 then (1,0) else (0,1) : ℂ × ℂ))) 0 := by
  let v : ℂ × ℂ := if a = 0 then (1,0) else (0,1)
  let g (w : ℂ) := z + w • v
  have hg : HasDerivAt g v 0 := by
    simpa [g] using (((hasDerivAt_id (0:ℂ)).smul_const v).const_add z)
  have h0 : z = g 0 := by simp [g]
  exact (hu.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hg h0).deriv.symm

/-- Restrict an analytic function to the coordinate line through the center and apply
the one-variable Cauchy inequality there. -/
private theorem partialD_closedBall_bound (a : Fin 2) {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    {R M : ℝ} (hR : 0 < R) (hu : AnalyticOnNhd ℂ u (closedBall z R))
    (hM : ∀ w ∈ closedBall z R, ‖u w‖ ≤ M) : ‖partialD a u z‖ ≤ M / R := by
  let v : ℂ × ℂ := if a = 0 then (1,0) else (0,1)
  let g (w : ℂ) := z + w • v
  have hv : ‖v‖ ≤ 1 := by by_cases h : a = 0 <;> simp [v, h, Prod.norm_def]
  have hg (w : ℂ) : HasDerivAt g v w := by
    simpa [g] using (((hasDerivAt_id w).smul_const v).const_add z)
  have hmem (w : ℂ) (hw : w ∈ closedBall 0 R) : g w ∈ closedBall z R := by
    rw [mem_closedBall, dist_eq_norm]
    simpa [g, norm_smul] using
      (mul_le_mul_of_nonneg_left hv (norm_nonneg w)).trans (by simpa using hw : ‖w‖ * 1 ≤ R)
  have hd : DifferentiableOn ℂ (u ∘ g) (closedBall 0 R) := fun w hw ↦
    ((hu _ (hmem w hw)).differentiableAt.comp w (hg w).differentiableAt).differentiableWithinAt
  have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR
    (hd.diffContOnCl_ball Subset.rfl) (fun w hw ↦ hM _ (hmem w (sphere_subset_closedBall hw)))
  rw [partialD_eq_deriv_coordinateLine a (hu _ (mem_closedBall_self hR.le))]
  exact hc

private theorem cauchyOrderFactor_pos (n : ℕ) : 0 < cauchyOrderFactor n := by
  induction n with
  | zero => norm_num [cauchyOrderFactor]
  | succ n ih => exact mul_pos (pow_pos (by norm_num) _) ih

private theorem coordinateJet_closedBall_bound (axes : List (Fin 2)) {u : ℂ × ℂ → ℂ}
    {z : ℂ × ℂ} {R M : ℝ} (hR : 0 < R) (hu : AnalyticOnNhd ℂ u (closedBall z R))
    (hM : ∀ w ∈ closedBall z R, ‖u w‖ ≤ M) :
    ‖coordinateJet axes u z‖ ≤ cauchyOrderFactor axes.length * M / R ^ axes.length := by
  induction axes generalizing z R with
  | nil => simpa [coordinateJet, cauchyOrderFactor] using hM z (mem_closedBall_self hR.le)
  | cons a l ih =>
    have hhalf : 0 < R/2 := by positivity
    have hsub : closedBall z (R/2) ⊆ closedBall z R := closedBall_subset_closedBall (by linarith)
    have hnext (w : ℂ × ℂ) (hw : w ∈ closedBall z (R/2)) := by
      have hball : closedBall w (R/2) ⊆ closedBall z R := closedBall_subset_closedBall' (by
        have := mem_closedBall.mp hw
        linarith)
      exact ih hhalf (hu.mono hball) (fun p hp ↦ hM p (hball hp))
    have h := partialD_closedBall_bound a hhalf (fun w hw ↦ coordinateJet_analyticAt l (hu w (hsub hw))) hnext
    refine h.trans_eq ?_
    simp only [List.length_cons, cauchyOrderFactor, div_pow, pow_succ]
    field_simp

private theorem foldr_partialD_replicate (a : Fin 2) (n : ℕ) (u : ℂ × ℂ → ℂ) :
    coordinateJet (List.replicate n a) u = (partialD a)^[n] u := by
  induction n with
  | zero => rfl
  | succ n ih => simp [coordinateJet, List.replicate_succ, Function.iterate_succ_apply', ← ih]

/-- The ordinary Cauchy estimate for every ordered mixed partial on a closed polydisk. -/
theorem mixedD_closedBall_bound (t x : ℕ) {u : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    {R M : ℝ} (hR : 0 < R) (hu : AnalyticOnNhd ℂ u (closedBall z R))
    (hM : ∀ w ∈ closedBall z R, ‖u w‖ ≤ M) :
    ‖mixedD t x u z‖ ≤ cauchyOrderFactor (t+x) * M / R^(t+x) := by
  have h := coordinateJet_closedBall_bound (List.replicate t 0 ++ List.replicate x 1) hR hu hM
  have heq : coordinateJet (List.replicate t 0 ++ List.replicate x 1) u = mixedD t x u := by
    unfold coordinateJet
    rw [List.foldr_append]
    exact (foldr_partialD_replicate 0 t _).trans (congrArg ((partialD 0)^[t]) (foldr_partialD_replicate 1 x _))
  simpa only [heq, List.length_append, List.length_replicate] using h

/-- Equation (6.9) with a finite pointwise majorant for the weighted supremum.
The same constant works for all splittings of total order `r`. -/
theorem weighted_cauchy (r : ℕ) (e b : ℝ) (hb : 0 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 1 ≤ N → ∀ {s' s : ℝ}, 1/2 ≤ s' → s' < s → s ≤ 1 →
      ∀ (u : ℂ × ℂ → ℂ), AnalyticOnNhd ℂ u (weightedDomain N b s) →
      ∀ {M : ℝ}, 0 ≤ M → (∀ w ∈ weightedDomain N b s, weight N w.1.re ^ e * ‖u w‖ ≤ M) →
      ∀ t x : ℕ, t+x = r → ∀ z ∈ weightedDomain N b s',
        ‖mixedD t x u z‖ ≤ C / (s-s')^r * weight N z.1.re ^ (-e+b*(r:ℝ)) * M := by
  let c := weightedDiskConstant b
  have hc : 0 < c := weightedDiskConstant_pos hb
  refine ⟨cauchyOrderFactor r * Real.exp (8*|e|) / c^r,
    div_pos (mul_pos (cauchyOrderFactor_pos r) (Real.exp_pos _)) (pow_pos hc _), ?_⟩
  intro N hN s' s hs' hgap hs u hu M hM hbound t x htx z hz
  let W := weight N z.1.re
  have hW : 0 < W := zero_lt_one.trans_le (weight_one_le hN _)
  let R := c * (s-s') * W ^ (-b)
  have hgp : 0 < s-s' := sub_pos.mpr hgap
  have hA := Real.rpow_pos_of_pos hW (-b)
  have hR : 0 < R := mul_pos (mul_pos hc hgp) hA
  have hc1 : c ≤ 1 := by
    change (2+8*b)⁻¹ ≤ 1
    exact inv_le_one_of_one_le₀ (by linarith)
  have hR1 : R ≤ 1 := mul_le_one₀ (mul_le_one₀ hc1 hgp.le (by linarith)) hA.le
    (Real.rpow_le_one_of_one_le_of_nonpos (weight_one_le hN _) (neg_nonpos.mpr hb))
  have hsub : closedBall z R ⊆ weightedDomain N b s := weighted_closedBall_subset hN hb hs' hgap hs hz
  have hlocal (w : ℂ × ℂ) (hw : w ∈ closedBall z R) :
      ‖u w‖ ≤ M * (W ^ (-e) * Real.exp (8*|e|)) := by
    have hWw := zero_lt_one.trans_le (weight_one_le hN w.1.re)
    have hnorm : ‖u w‖ ≤ M * weight N w.1.re ^ (-e) := by
      rw [Real.rpow_neg hWw.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hWw e)]
      simpa [mul_comm] using hbound w (hsub hw)
    have hcomparison := weight_rpow_le_mul_exp hN (-e) hw
    rw [abs_neg] at hcomparison
    apply hnorm.trans (mul_le_mul_of_nonneg_left (hcomparison.trans ?_) hM)
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_pos_of_pos hW _).le
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hR1 (abs_nonneg e)]
  have h := mixedD_closedBall_bound t x hR (hu.mono hsub) hlocal
  rw [htx] at h
  apply h.trans_eq
  change cauchyOrderFactor r * (M * (W ^ (-e) * Real.exp (8*|e|))) /
    (c*(s-s')*W^(-b))^r = _ * W ^ (-e+b*(r:ℝ)) * M
  rw [Real.rpow_add hW, Real.rpow_mul hW.le, Real.rpow_natCast, Real.rpow_neg hW.le b]
  simp only [mul_pow, inv_pow]
  field_simp

/-- The literal supremum form of (6.9), with finiteness of the weighted supremum explicit. -/
theorem weighted_cauchy_sup (r : ℕ) (e b : ℝ) (hb : 0 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 1 ≤ N → ∀ {s' s : ℝ}, 1/2 ≤ s' → s' < s → s ≤ 1 →
      ∀ (u : ℂ × ℂ → ℂ), AnalyticOnNhd ℂ u (weightedDomain N b s) →
      let values := (fun w : ℂ × ℂ ↦ weight N w.1.re ^ e * ‖u w‖) '' weightedDomain N b s
      BddAbove values → ∀ t x : ℕ, t+x = r → ∀ z ∈ weightedDomain N b s',
        ‖mixedD t x u z‖ ≤ C / (s-s')^r * weight N z.1.re ^ (-e+b*(r:ℝ)) * sSup values := by
  obtain ⟨C, hC, h⟩ := weighted_cauchy r e b hb
  refine ⟨C, hC, ?_⟩
  intro N hN s' s hs' hgap hs u hu values hB
  have hbound (w : ℂ × ℂ) (hw : w ∈ weightedDomain N b s) :
      weight N w.1.re ^ e * ‖u w‖ ≤ sSup values := le_csSup hB ⟨w, hw, rfl⟩
  have hW := zero_lt_one.trans_le (weight_one_le hN 0)
  have hzero : (0 : ℂ × ℂ) ∈ weightedDomain N b s := by
    change max |(0:ℂ).im| |(0:ℂ).im| < s * weight N (0:ℂ).re ^ (-b)
    simpa using mul_pos (by linarith : 0 < s) (Real.rpow_pos_of_pos hW (-b))
  have hM : 0 ≤ sSup values :=
    (mul_nonneg (Real.rpow_pos_of_pos hW e).le (norm_nonneg _)).trans (hbound 0 hzero)
  exact h hN hs' hgap hs u hu hM hbound

end HyperbolicPlane
