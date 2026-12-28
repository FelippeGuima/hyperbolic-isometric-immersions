import Manuscript.GraphProof
import Manuscript.Seed
import Manuscript.EstimateStrip

/-! The projected derivative estimate of §4 from the strip expansion and
the first-order estimates in §3. Derivatives at joins are compared within
a closed strip on which the frequency is fixed. -/

noncomputable section
open Set
open scoped ContDiff
namespace IndependentApproximation

private def π₀ : Space →L[ℝ] Plane :=
  (EuclideanSpace.proj (𝕜 := ℝ) 0).prod (EuclideanSpace.proj 1)

private def projectedError (c : ℝ) (P : Expansion) (u : Plane) : Plane :=
  π₀ (P.F u) - IndependentGraph.shortPlane (fun t => (Γ c t 0, Γ c t 1)) c u

private def projectedSlow (c : ℝ) (P : Expansion) (u : Plane) : Plane :=
  π₀ (P.curve u.1 - Γ c u.1)

private def projectedWave (P : Expansion) (N : ℕ) (b : Strip) (i : ℕ) (u : Plane) : Plane :=
  (z N b ^ i) • π₀ (P.U b i (u.1, k N b * u.2))

variable {c Ω : ℝ} {χ lam : ℝ → ℝ} {L N : ℕ} {P : Expansion} {b : Strip}

/-- Differentiate the finite sum within a strip, including its endpoints. -/
private theorem projected_sum_bound {s : Set Plane} {u : Plane} (hu : u ∈ s)
    (hs : UniqueDiffWithinAt ℝ s u) {E A : Plane → Plane} {W : ℕ → Plane → Plane}
    (I : Finset ℕ) {S : ℝ} {C : ℕ → ℝ} {n : ℝ}
    (he : DifferentiableAt ℝ E u)
    (heq : EqOn E (fun v => A v + ∑ i ∈ I, W i v) s)
    (ha : DifferentiableAt ℝ A u ∧ ‖fderiv ℝ A u‖ ≤ S / n)
    (hw : ∀ i ∈ I, DifferentiableAt ℝ (W i) u ∧ ‖fderiv ℝ (W i) u‖ ≤ C i / n) :
    ‖fderiv ℝ E u‖ ≤ (S + ∑ i ∈ I, C i) / n := by
  have hd : ∀ i ∈ I, DifferentiableAt ℝ (W i) u := fun i hi => (hw i hi).1
  have hD := DifferentiableAt.fun_sum hd
  rw [← he.fderivWithin hs, fderivWithin_congr' heq hu,
    (ha.1.fun_add hD).fderivWithin hs, fderiv_fun_add ha.1 hD, fderiv_fun_sum hd,
    add_div, Finset.sum_div]
  exact (norm_add_le ..).trans (add_le_add ha.2
    ((norm_sum_le ..).trans (Finset.sum_le_sum fun i hi => (hw i hi).2)))

private theorem projected_norm {v : Space} {C : ℝ} (h : boundedBy v C) : ‖π₀ v‖ ≤ C := by
  rw [Prod.norm_def]
  exact max_le (by simpa only [Real.norm_eq_abs] using (show |v 0| ≤ C from h 0))
    (by simpa only [Real.norm_eq_abs] using (show |v 1| ≤ C from h 1))

private theorem project_V (c Ω : ℝ) (χ lam : ℝ → ℝ) (b : Strip) (t θ : ℝ) :
    π₀ (V c Ω χ lam b t θ) = 0 := by
  change ((V c Ω χ lam b t θ) 0, (V c Ω χ lam b t θ) 1) = (0, 0)
  simp [V, basis, EuclideanSpace.single_apply]

/-- The angular derivative of the projected first wave vanishes, and
the zero mean fixes its constant value on each ruling. -/
theorem project_first_profile (hL : 2 ≤ L) (ha : ansatz c Ω χ lam L N P)
    {t : ℝ} (ht : onStrip b t) (θ : ℝ) : IndependentGraph.project (P.U b 1 (t, θ)) = 0 := by
  obtain ⟨_, _, hu, hv⟩ := ha.2.2.2 b t ht
  obtain ⟨_, _, hd, _, hmean⟩ := hu 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  let f := fun y => P.U b 1 (t, y)
  have hf : Differentiable ℝ f := fun y =>
    ((hd y).differentiableAt (by simp)).comp y
      (differentiableAt_const t |>.prodMk differentiableAt_id)
  have hder (y : ℝ) : deriv (π₀ ∘ f) y = 0 := by
    rw [(π₀.hasFDerivAt.comp_hasDerivAt y (hf y).hasDerivAt).deriv]
    change π₀ (deriv (fun z => P.U b 1 (t, z)) y) = 0
    rw [hv, project_V]
  have heq : (fun y => π₀ (f y)) = fun _ => π₀ (f θ) :=
    funext fun y => is_const_of_deriv_eq_zero (π₀.differentiable.comp hf) hder y θ
  have hint := π₀.intervalIntegral_comp_comm
    (hf.continuous.intervalIntegrable (0 : ℝ) (2 * Real.pi) (μ := MeasureTheory.volume))
  change (∫ y in (0 : ℝ)..(2 * Real.pi), f y) = 0 at hmean
  rw [hmean, map_zero, heq, intervalIntegral.integral_const, sub_zero] at hint
  exact (smul_eq_zero.mp hint).resolve_left (by positivity)

private theorem projected_identity (hL : 2 ≤ L) (ha : ansatz c Ω χ lam L N P) :
    EqOn (projectedError c P)
      (fun u => projectedSlow c P u + ∑ i ∈ Finset.Icc 2 L, projectedWave P N b i u)
      {u : Plane | onStrip b u.1} := by
  rintro ⟨t,x⟩ ht
  have h₁ : π₀ (P.U b 1 (t, k N b * x)) = 0 :=
    project_first_profile hL ha (t := t) (b := b) ht _
  have hbase : IndependentGraph.shortPlane (fun u => (Γ c u 0, Γ c u 1)) c (t,x) =
      π₀ (Γ c t) + (c * x) • π₀ (basis 0) := by
    change (Γ c t 0 + c*x, Γ c t 1) =
      (Γ c t 0 + (c*x) * basis 0 0, Γ c t 1 + (c*x) * basis 0 1)
    simp [basis, EuclideanSpace.single_apply]
  have hI : Finset.Icc 1 L = insert 1 (Finset.Icc 2 L) := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  unfold projectedError projectedSlow projectedWave
  rw [(ha.2.2.2 b t ht).1 x, hbase, hI, Finset.sum_insert (by simp),
    map_add, map_add, map_smul, map_add, map_smul, h₁, smul_zero, zero_add, map_sum]
  simp only [map_smul, map_sub]
  abel

private theorem projectedSlow_bound {S : ℝ} {u : Plane}
    (hc : 0 < c) (hc1 : c < 1) (hS : 0 < S) (hcurve : ContDiff ℝ ∞ P.curve)
    (h : boundedBy (deriv P.curve u.1 - Y c u.1) (S * (N : ℝ)⁻¹ * a u.1 ^ (-6 : ℤ))) :
    DifferentiableAt ℝ (projectedSlow c P) u ∧
      ‖fderiv ℝ (projectedSlow c P) u‖ ≤ S / N := by
  have hder := π₀.hasFDerivAt.comp_hasDerivAt u.1
    (((hcurve.differentiable (by simp) u.1).hasDerivAt).sub (hasDerivAt_Γ hc hc1 u.1))
  have hd := hder.hasFDerivAt.comp u (hasFDerivAt_fst (𝕜 := ℝ) (p := u))
  refine ⟨hd.differentiableAt, ?_⟩
  have hderEq := hd.fderiv
  change fderiv ℝ (projectedSlow c P) u = _ at hderEq
  rw [hderEq]
  apply (ContinuousLinearMap.opNorm_comp_le ..).trans
  rw [ContinuousLinearMap.norm_smulRight_apply, norm_one, one_mul, div_eq_mul_inv]
  apply (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..)).trans
  apply (projected_norm h).trans
  have ha := zpow_le_zpow_right₀ (a_ge_one u.1) (show (-6 : ℤ) ≤ 0 by decide)
  rw [zpow_zero] at ha
  exact mul_le_of_le_one_right (by positivity) ha

private theorem profile_opnorm {U : Plane → Space} {w : Plane} {B : ℝ}
    (hd : DifferentiableAt ℝ U w)
    (ht : boundedBy (mixed 1 0 U w) B) (hθ : boundedBy (mixed 0 1 U w) B) :
    ‖fderiv ℝ (π₀ ∘ U) w‖ ≤ 2 * B := by
  let A := fderiv ℝ (π₀ ∘ U) w
  have hAt : A (1,0) = π₀ (mixed 1 0 U w) := by
    have h := hd.hasFDerivAt.comp_hasDerivAt w.1
      ((hasDerivAt_id' w.1).prodMk (hasDerivAt_const w.1 w.2))
    simp only [A, fderiv_comp w π₀.differentiableAt hd, π₀.fderiv,
      ContinuousLinearMap.comp_apply, mixed, iteratedDeriv_one, iteratedDeriv_zero]
    exact congrArg π₀ h.deriv.symm
  have hAθ : A (0,1) = π₀ (mixed 0 1 U w) := by
    have h := hd.hasFDerivAt.comp_hasDerivAt w.2
      ((hasDerivAt_const w.2 w.1).prodMk (hasDerivAt_id' w.2))
    simp only [A, fderiv_comp w π₀.differentiableAt hd, π₀.fderiv,
      ContinuousLinearMap.comp_apply, mixed, iteratedDeriv_one, iteratedDeriv_zero]
    exact congrArg π₀ h.deriv.symm
  have h₁ : ‖A (1,0)‖ ≤ B := hAt ▸ projected_norm ht
  have h₂ : ‖A (0,1)‖ ≤ B := hAθ ▸ projected_norm hθ
  have hB := (norm_nonneg _).trans h₁
  apply A.opNorm_le_bound (by positivity)
  intro v
  have hv : v = v.1 • ((1,0) : Plane) + v.2 • ((0,1) : Plane) := by ext <;> simp
  calc
    ‖A v‖ = ‖v.1 • A (1,0) + v.2 • A (0,1)‖ := by
      conv_lhs => rw [hv, map_add, map_smul, map_smul]
    _ ≤ ‖v.1‖ * ‖A (1,0)‖ + ‖v.2‖ * ‖A (0,1)‖ := by
      rw [← norm_smul, ← norm_smul]
      exact norm_add_le _ _
    _ ≤ ‖v‖ * B + ‖v‖ * B := add_le_add
      (mul_le_mul (norm_fst_le v) h₁ (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul (norm_snd_le v) h₂ (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

private theorem k_ge_one (hN : 1 ≤ N) (b : Strip) : 1 ≤ k N b := by
  apply one_le_mul_of_one_le_of_one_le (by exact_mod_cast hN)
  cases b with
  | none => exact le_rfl
  | some j => exact one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ))

/-- In a differentiated profile one factor k is lost. The remaining
i - 1 inverse powers absorb the growth of the profile whenever i ≥ 2. -/
private theorem wave_weight {i : ℕ} {t C : ℝ}
    (hN : 1 ≤ N) (hi : 2 ≤ i) (hC : 0 < C) (ha : a t ^ 8 ≤ 4 * d b) :
    z N b ^ i * (2 * (C * a t ^ (3 * i - 2)) * k N b) ≤ 2 * C * 4 ^ (i - 1) / N := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hk := zero_lt_one.trans_le (k_ge_one hN b)
  have hz : 0 < z N b := inv_pos.mpr hk
  have ha' : a t ^ (3 * i - 2) ≤ (4 * d b) ^ (i - 1) := by
    calc
      _ ≤ a t ^ (8 * (i - 1)) := pow_le_pow_right₀ (a_ge_one t) (by omega)
      _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) ha _
  have hcancel : z N b * (4 * d b) = 4 / N := by
    have hd : 0 < d b := by cases b <;> simp [d]
    have hn' := zero_lt_one.trans_le hn
    unfold z k
    field_simp
  have he : z N b ^ i * k N b = z N b ^ (i - 1) := by
    calc
      _ = (z N b ^ (i - 1) * z N b) * k N b := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ i)]
      _ = _ := by rw [mul_assoc, show z N b * k N b = 1 from inv_mul_cancel₀ hk.ne', mul_one]
  calc
    _ = 2 * C * ((z N b ^ i * k N b) * a t ^ (3 * i - 2)) := by ring
    _ = 2 * C * (z N b ^ (i - 1) * a t ^ (3 * i - 2)) := by rw [he]
    _ ≤ 2 * C * (z N b ^ (i - 1) * (4 * d b) ^ (i - 1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha' (by positivity)) (by positivity)
    _ = 2 * C * 4 ^ (i - 1) / (N : ℝ) ^ (i - 1) := by
      rw [← mul_pow, hcancel, div_pow, mul_div_assoc]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      simpa using pow_le_pow_right₀ hn (show 1 ≤ i - 1 by omega)

private def angularScale (K : ℝ) : Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (K • ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem angularScale_norm {K : ℝ} (hK : 1 ≤ K) : ‖angularScale K‖ ≤ K := by
  have hk := zero_le_one.trans hK
  apply (angularScale K).opNorm_le_bound hk
  intro v
  rw [Prod.norm_def]
  refine max_le ((norm_fst_le v).trans (le_mul_of_one_le_left (norm_nonneg v) hK)) ?_
  change ‖K • v.2‖ ≤ K * ‖v‖
  rw [norm_smul, Real.norm_of_nonneg hk]
  exact mul_le_mul_of_nonneg_left (norm_snd_le v) hk

private theorem projectedWave_bound {i : ℕ} {C : ℝ} {u : Plane}
    (hN : 1 ≤ N) (hi : 2 ≤ i) (hC : 0 < C) (ha : a u.1 ^ 8 ≤ 4 * d b)
    (hU : ContDiffAt ℝ ∞ (P.U b i) (u.1, k N b * u.2))
    (ht : boundedBy (mixed 1 0 (P.U b i) (u.1, k N b * u.2)) (C * a u.1 ^ (3 * i - 2)))
    (hθ : boundedBy (mixed 0 1 (P.U b i) (u.1, k N b * u.2)) (C * a u.1 ^ (3 * i - 2))) :
    DifferentiableAt ℝ (projectedWave P N b i) u ∧
      ‖fderiv ℝ (projectedWave P N b i) u‖ ≤ 2 * C * 4 ^ (i - 1) / N := by
  let T := angularScale (k N b)
  have hd : DifferentiableAt ℝ (P.U b i) (T u) := hU.differentiableAt (by simp)
  have hπ := π₀.differentiableAt.comp (T u) hd
  have hg := hπ.comp u T.differentiableAt
  refine ⟨hg.const_smul (z N b ^ i), ?_⟩
  change ‖fderiv ℝ ((z N b ^ i) • ((π₀ ∘ P.U b i) ∘ T)) u‖ ≤ _
  have hk := k_ge_one hN b
  have hz : 0 ≤ z N b := inv_nonneg.mpr (zero_le_one.trans hk)
  rw [fderiv_const_smul hg, norm_smul, Real.norm_of_nonneg (pow_nonneg hz i),
    fderiv_comp u hπ T.differentiableAt, T.fderiv]
  refine le_trans ?_ (wave_weight hN hi hC ha)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hz i)
  exact (ContinuousLinearMap.opNorm_comp_le ..).trans
    (mul_le_mul (profile_opnorm hd ht hθ) (angularScale_norm hk) (norm_nonneg _)
      ((norm_nonneg _).trans (profile_opnorm hd ht hθ)))

/-- The estimate in the proof of Proposition 4.1. The bound uses only
the ansatz, first profile derivatives and the slow velocity error. -/
theorem projectedEstimate_of_expansion
    (hc : 0 < c) (hc1 : c < 1) (P : ℕ → ℕ → Expansion)
    (h : ∀ L : ℕ, 2 ≤ L →
      (∀ N : ℕ, 1 ≤ N → ansatz c Ω χ lam L N (P L N)) ∧
        profileBounds L (P L) ∧ slowBounds c (P L)) :
    IndependentGraph.ProjectedEstimate
      (IndependentGraph.shortPlane (fun t => (Γ c t 0, Γ c t 1)) c)
      (fun L N => (P L N).F) := by
  intro L hL
  obtain ⟨ha, hp, hs⟩ := h L hL
  obtain ⟨C, hC, hp₁⟩ := hp 1
  obtain ⟨S, hS, hs₀⟩ := hs.2 0
  refine ⟨S + ∑ i ∈ Finset.Icc 2 L, 2 * C * 4 ^ (i - 1), by positivity, ?_⟩
  intro N hN
  have hA := ha N hN
  refine ⟨hA.1.of_le (by simp), ?_⟩
  intro u
  obtain ⟨b, hu, hdiff⟩ := strip_uniqueDiff u
  have he : DifferentiableAt ℝ (projectedError c (P L N)) u :=
    (π₀.differentiableAt.comp u (hA.1.differentiable (by simp) u)).sub
      ((seed_baseData hc hc1).1.differentiable le_rfl u)
  have hslow := hs₀ N hN u.1
  rw [iteratedDeriv_zero] at hslow
  refine projected_sum_bound (u := u) hu hdiff (Finset.Icc 2 L) he
    (projected_identity hL hA)
    (projectedSlow_bound hc hc1 hS hA.2.1 hslow) ?_
  intro i hi
  have hi₂ := Finset.mem_Icc.mp hi
  have hi₁ : i ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨by omega, hi₂.2⟩
  have hU := ((hA.2.2.2 b u.1 hu).2.2.1 i hi₁).2.2.1
  have hb := (hp₁ N hN b u.1 hu i hi₁).1
  exact projectedWave_bound hN hi₂.1 hC (strip_frequency hu) (hU _) (hb 1 0 le_rfl _) (hb 0 1 le_rfl _)

/-- Proposition 4.1 for every fixed family of expansions with the
corresponding bounds of Proposition 3.1. -/
theorem proposition4_1_of_expansion (hc : 0 < c) (hc1 : c < 1)
    (P : ℕ → ℕ → Expansion)
    (h : ∀ L : ℕ, 2 ≤ L →
      (∀ N : ℕ, 1 ≤ N → ansatz c Ω χ lam L N (P L N)) ∧
        profileBounds L (P L) ∧ slowBounds c (P L)) :
    IndependentGraph.Proposition4_1 (fun L N => (P L N).F) :=
  IndependentGraph.abstractProjectionLemma _ _ (seed_baseData hc hc1)
    (projectedEstimate_of_expansion hc hc1 P h)

end IndependentApproximation
