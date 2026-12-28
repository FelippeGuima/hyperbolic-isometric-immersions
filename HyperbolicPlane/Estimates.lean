import HyperbolicPlane.Profiles

/-! The real-variable estimates and the stability step in §7. -/

noncomputable section

namespace HyperbolicPlane.Profiles

private theorem iteratedPartialD_neg (axis : Fin 2) (k : ℕ) (f : Plane → ℝ) :
    (partialD axis)^[k] (-f) = -((partialD axis)^[k] f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext p
    simp [partialD, fderiv_neg]

private theorem mixedD_neg (j h : ℕ) (f : Plane → ℝ) :
    mixedD j h (-f) = -(mixedD j h f) := by
  simp only [mixedD, iteratedPartialD_neg]

/-- The two exponent inequalities of §7 turn the defect into a power of `weight`.
The loss `3^(8*A)` is uniform in both the frequency and the point. -/
theorem defectPowers_le_weight {N h L : ℕ} {A : ℝ} (hN : 1 ≤ N) (hA : 0 < A)
    (hL : (h : ℝ) + A ≤ L) (hL' : 8 * ((h : ℝ) + A) + 2 ≤ 5 * L) (t : ℝ) :
    (N : ℝ) ^ ((h : ℤ) - L) * Real.cosh t ^ (8 * (h : ℤ) + 2 - 5 * L) ≤
      (3 : ℝ) ^ (8*A) * weight N t ^ (-A) := by
  set a := Real.cosh t
  have ha : 1 ≤ a := Real.one_le_cosh _
  have ha' : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hn' : 0 ≤ (N : ℝ) := by positivity
  have hs : 0 < 2+a := by linarith
  have hnPow : (N : ℝ) ^ ((h : ℤ) - L) ≤ (N : ℝ)^(-A) := by
    rw [← Real.rpow_intCast]
    apply Real.rpow_le_rpow_of_exponent_le hn
    push_cast
    linarith only [hL]
  have haPow : a ^ (8 * (h : ℤ) + 2 - 5 * L) ≤ a ^ (-(8*A)) := by
    rw [← Real.rpow_intCast]
    apply Real.rpow_le_rpow_of_exponent_le ha
    push_cast
    linarith only [hL']
  have hratio : a ^ (-(8*A)) ≤ ((2+a)/3) ^ (-(8*A)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have hw : weight N t ^ (-A) = (N : ℝ)^(-A) * (2+a)^(-(8*A)) := by
    unfold weight
    change ((N : ℝ) * (2+a)^8)^(-A) = _
    rw [Real.mul_rpow hn' (by positivity), ← Real.rpow_natCast (2+a) 8,
      ← Real.rpow_mul hs.le]
    norm_num
  rw [Real.div_rpow hs.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3), div_inv_eq_mul] at hratio
  calc
    _ ≤ (N : ℝ)^(-A) * ((2+a)^(-(8*A)) * 3^(8*A)) :=
      mul_le_mul hnPow (haPow.trans hratio) (by positivity) (by positivity)
    _ = _ := by rw [hw]; ring

/-- Uniform real error at every finite order, for the same approximation family after shifting
its truncation order by four. -/
theorem realError_of_bounds {s : Seed} {c : ℝ} {B : Approximation}
    (hb : ∀ L ≥ 4, Bounds s c B L) :
    RealError (target s c) (fun L N => B.F (L+4) N) 0 := by
  intro m A hA
  obtain ⟨L, hL⟩ := exists_nat_gt (8*((m : ℝ) + A)+2)
  have hB := hb (L+4) (by omega)
  choose C hC hdef using hB.defect
  let constants (i : Fin (m+1) × Fin (m+1)) := C i.1.val i.2.val
  obtain ⟨K, hK⟩ := (Set.finite_range constants).bddAbove
  refine ⟨L, Nat.zero_le _, max K 1 * 3 ^ (8*A), by positivity, 2, le_rfl, ?_⟩
  intro N hN j h hjh p k
  have hn : 1 ≤ N := by omega
  have hh : (h : ℝ) ≤ m := by exact_mod_cast (show h ≤ m by omega)
  have hc : C j h ≤ max K 1 := le_trans (hK ⟨(⟨j, by omega⟩, ⟨h, by omega⟩), rfl⟩) (le_max_left _ _)
  have hcomp := defectPowers_le_weight (L := L+4) (h := h) hn hA
    (by push_cast; linarith) (by push_cast; linarith) p.1
  let f := fun u : Plane => metricEntries (B.F (L+4) N) u k - target s c u k
  have hneg : (fun u => target s c u k - metricEntries (B.F (L+4) N) u k) = -f := by
    funext u
    simp [f]
  rw [hneg, mixedD_neg, Pi.neg_apply, abs_neg]
  calc
    _ ≤ C j h * (N : ℝ)^((h : ℤ)-(L+4 : ℕ)) * Real.cosh p.1^(8*(h : ℤ)+2-5*(L+4 : ℕ)) :=
      hdef j h N hn p k
    _ ≤ max K 1 * (3^(8*A) * weight N p.1^(-A)) := by
      rw [mul_assoc]
      exact mul_le_mul hc hcomp (by positivity) (by positivity)
    _ = _ := by ring

/-- A constant at each positive jet order controls all mixed partials of that order under the
same truncation shift. The exponent is valid with any nonnegative growth offset. -/
theorem positiveJets_of_bounds {s : Seed} {c : ℝ} {B : Approximation} (L : ℕ)
    (hb : Bounds s c B (L+4)) {d : ℝ} (hd : 0 ≤ d) :
    ∃ C : ℕ → ℝ, (∀ r, 0 < C r) ∧ ∀ N ≥ 2, ∀ j h : ℕ, 0 < j+h → ∀ p : Plane,
      ‖mixedD j h (B.F (L+4) N) p‖ ≤ C (j+h) * weight N p.1 ^ ((j+h : ℕ) + d) := by
  classical
  have hex (r : ℕ) : ∃ C > (0 : ℝ), ∀ N ≥ 1, ∀ j h : ℕ, j+h = r → 0 < r → ∀ p : Plane,
      ‖mixedD j h (B.F (L+4) N) p‖ ≤ C * weight N p.1 ^ r := by
    by_cases hr : 0 < r
    · obtain ⟨C, hc, hC⟩ := hb.positiveJets r hr
      exact ⟨C, hc, fun N hN j h hh _ p => hC N hN j h hh p⟩
    · exact ⟨1, zero_lt_one, fun _ _ _ _ _ h => (hr h).elim⟩
  choose C hc hC using hex
  refine ⟨C, hc, ?_⟩
  intro N hN j h hpos p
  apply (hC (j+h) N (by omega) j h rfl hpos p).trans
  apply mul_le_mul_of_nonneg_left _ (hc _).le
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le _ (by linarith)
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  exact one_le_mul_of_one_le_of_one_le hn (one_le_pow₀ (by linarith [Real.one_le_cosh p.1]))

/-- The three coordinate entries determine the full bilinear form on arbitrary tangent vectors. -/
theorem induces_of_metricEntries_target {s : Seed} {c : ℝ} {F : Surface}
    (hg : metricEntries F = target s c) : Induces F (shearedMetric (shearRate s c)) := by
  intro p v w
  let D := fderiv ℝ F p
  let a : Ambient := D (1,0)
  let b : Ambient := D (0,1)
  have haa : inner ℝ a a = 1 + Real.cosh p.1^2 * shearRate s c p.1^2 :=
    congrFun (congrFun hg p) 0
  have hab : inner ℝ a b = Real.cosh p.1^2 * shearRate s c p.1 :=
    congrFun (congrFun hg p) 1
  have hbb : inner ℝ b b = Real.cosh p.1^2 := congrFun (congrFun hg p) 2
  have hba : inner ℝ b a = Real.cosh p.1^2 * shearRate s c p.1 := (real_inner_comm _ _).trans hab
  have decomp (u : Plane) : D u = u.1 • a + u.2 • b := by
    have hu : u = u.1 • ((1,0) : Plane) + u.2 • ((0,1) : Plane) := by ext <;> simp
    change D u = _
    conv_lhs => rw [hu, map_add, map_smul, map_smul]
  change inner ℝ (D v) (D w) = _
  rw [decomp v, decomp w]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    haa, hab, hba, hbb, shearedMetric]
  ring

/-- A correction of size `C * weight⁻²` is inside the tube once its frequency absorbs the
constant in the two directional derivative estimates. -/
private theorem correction_weight_le_tube (C ε : ℝ) (N : ℕ) (t : ℝ)
    (hε : 0 < ε) (hn : 1 ≤ N) (hsize : 2*C ≤ ε * N) :
    2 * (C * weight N t ^ (-(2 : ℝ))) ≤ ε / Real.cosh t^2 := by
  set a := Real.cosh t
  have ha : 1 ≤ a := Real.one_le_cosh t
  have hnp : 1 ≤ (N : ℝ) := by exact_mod_cast hn
  have hN : 0 < (N : ℝ) := by linarith
  have hbase : a ≤ (2+a)^8 := le_trans (by linarith : a ≤ 2+a)
    (le_self_pow₀ (by linarith : 1 ≤ 2+a) (by norm_num))
  have hw : (N:ℝ) * a ≤ weight N t := mul_le_mul_of_nonneg_left hbase hN.le
  have hwpos : 0 < weight N t := lt_of_lt_of_le (mul_pos hN (by linarith)) hw
  rw [Real.rpow_neg hwpos.le, Real.rpow_two, ← mul_assoc, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (sq_pos_of_pos hwpos) (sq_pos_of_pos (by linarith : 0 < a))).mpr
  have hsq := pow_le_pow_left₀ (mul_nonneg hN.le (by linarith)) hw 2
  calc
    2 * C * a^2 ≤ (ε * (N:ℝ)^2) * a^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact hsize.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hnp (by decide : 2 ≠ 0)) hε.le)
    _ = ε * ((N : ℝ) * a)^2 := by ring
    _ ≤ ε * weight N t ^ 2 := mul_le_mul_of_nonneg_left hsq hε.le

/-- Keep the frequency and the value estimate for the thin-tube construction in §7. -/
theorem corrected_embeddings {g : Tensor} {F : Family}
    (hcorr : CorrectionConclusion g (fun L N => F (L+4) N) 2)
    (htube : TubeConclusion F) :
    ∃ L : ℕ, ∃ C > (0 : ℝ), ∀ᶠ N in Filter.atTop, ∃ f : Surface,
      (∀ p, AnalyticAt ℝ f p) ∧ Topology.IsEmbedding f ∧ IsProperMap f ∧
      metricEntries f = g ∧ ∀ p, ‖f p - F (L+4) N p‖ ≤ C / (N : ℝ)^2 := by
  obtain ⟨L, C, hC, Nc, hNc, hcorr⟩ := hcorr
  obtain ⟨ε, hε, htube⟩ := htube
  obtain ⟨Nt, _, htube⟩ := htube (L+4) (by omega)
  obtain ⟨n, hn⟩ := exists_nat_gt (2*C/ε)
  refine ⟨L, C, hC, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop n, Filter.eventually_ge_atTop Nc,
    Filter.eventually_ge_atTop Nt] with N hn' hcn htn
  have hN : 1 ≤ N := by omega
  have hsize : 2*C ≤ ε * N := by
    rw [mul_comm ε]
    apply (div_le_iff₀ hε).mp
    exact hn.le.trans (by exact_mod_cast hn')
  obtain ⟨f, hf, hg, hc⟩ := hcorr N hcn
  obtain ⟨hstable, hsmooth, _⟩ := htube N htn
  let H := f - F (L+4) N
  have hH : ContDiff ℝ 1 H :=
    (contDiff_iff_contDiffAt.mpr fun p => (hf p).contDiffAt).sub (hsmooth.of_le (by simp))
  have htolerated : Tolerated ε H := by
    intro p
    have hnorm (axis : Fin 2) : ‖partialD axis H p‖ ≤ ‖fderiv ℝ H p‖ := by
      have hv : ‖(if axis = 0 then (1,0) else (0,1) : Plane)‖ = 1 := by split <;> norm_num
      simpa only [partialD, hv, mul_one] using
        (fderiv ℝ H p).le_opNorm (if axis = 0 then (1,0) else (0,1))
    have hp : ‖H p‖ + ‖fderiv ℝ H p‖ ≤ C * weight N p.1 ^ (-(2:ℝ)) := hc p
    apply le_trans _ (correction_weight_le_tube C ε N p.1 hε hN hsize)
    linarith [hnorm 0, hnorm 1, norm_nonneg (H p)]
  have hsum : F (L+4) N + H = f := by dsimp [H]; abel
  have he := (hstable H hH htolerated).2
  rw [hsum] at he
  refine ⟨f, hf, he.1, he.2.1, hg, fun p => ?_⟩
  have hnp : 0 < (N : ℝ) := by positivity
  have hwt : (N : ℝ) ≤ weight N p.1 := le_mul_of_one_le_right hnp.le
    (one_le_pow₀ (by linarith [Real.one_le_cosh p.1]))
  apply (le_add_of_nonneg_right (norm_nonneg _)).trans (hc p) |>.trans
  rw [Real.rpow_neg (hnp.le.trans hwt), Real.rpow_two, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left hC.le (by positivity) (pow_le_pow_left₀ hnp.le hwt _)

/-- Apply §4 to the perturbation in §6, with the reindexing that guarantees eligibility of
whatever truncation the correction theorem returns. -/
theorem exists_embedding_of_correction_tube {g : Tensor} {F : Family}
    (hcorr : CorrectionConclusion g (fun L N => F (L+4) N) 2)
    (htube : TubeConclusion F) :
    ∃ f : Surface, (∀ p, AnalyticAt ℝ f p) ∧ Topology.IsEmbedding f ∧ IsProperMap f ∧
      metricEntries f = g := by
  obtain ⟨_, _, _, h⟩ := corrected_embeddings hcorr htube
  obtain ⟨_, f, hf, he, hp, hg, _⟩ := h.exists
  exact ⟨f, hf, he, hp, hg⟩

end HyperbolicPlane.Profiles
