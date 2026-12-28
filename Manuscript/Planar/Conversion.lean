import HyperbolicSpace.Definitions
import Manuscript.Planar.MixedConversion
import Manuscript.Planar.Frame
import Manuscript.BalanceVelocity
import HyperbolicPlane.Primitive

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! Conversion from the signed cells of the recursive construction to
the strips in Proposition 3.1. Each profile has the same germ on the
entire relevant half of a strip, including both closed endpoints. -/

noncomputable section
open scoped ContDiff Topology
open IndependentApproximation (Strip onStrip extendCutoff cutoff balanced basis Γ Y)
namespace HyperbolicPlane.Profiles.Planar

variable {χ lam : ℝ → ℝ} {c Ω : ℝ} {b : Strip} {t : ℝ}

theorem signedCell_belongs (ht : onStrip b t) : belongs (signedCell b t) t := by
  cases b with
  | none => exact ht
  | some j =>
    by_cases h : 0 ≤ t
    · simpa only [onStrip, abs_of_nonneg h, signedCell, if_pos h, belongs,
        IndependentApproximation.h₀, width] using ht
    · simpa only [onStrip, abs_of_nonpos (le_of_not_ge h), signedCell, if_neg h, belongs,
        IndependentApproximation.h₀, width] using ht

theorem signedCell_multiplier (b : Strip) (t : ℝ) :
    (multiplier (signedCell b t) : ℝ) = IndependentApproximation.d b := by
  cases b with
  | none => simp [signedCell, multiplier, IndependentApproximation.d]
  | some j =>
    by_cases h : 0 ≤ t <;> simp [signedCell, h, multiplier, IndependentApproximation.d]

theorem signedCell_local (ht : onStrip b t) : ∀ᶠ u in 𝓝 t, signedCell b u = signedCell b t := by
  cases b with
  | none => exact Filter.Eventually.of_forall fun _ => rfl
  | some j =>
    have hpos : 0 < |t| := lt_of_lt_of_le
      (mul_pos (by positivity) (show 0 < IndependentApproximation.h₀ from width_pos)) ht.1
    rcases lt_or_gt_of_ne (abs_pos.mp hpos) with h | h
    · filter_upwards [gt_mem_nhds h] with u hu
      simp [signedCell, not_le.mpr hu, not_le.mpr h]
    · filter_upwards [lt_mem_nhds h] with u hu
      simp [signedCell, hu.le, h.le]

theorem convert_m_germ (A : Approximation) (L N i : ℕ) (ht : onStrip b t) :
    (convertExpansion A L N).m b i =ᶠ[𝓝 t] toSpace ∘ A.m L N (signedCell b t) i := by
  filter_upwards [signedCell_local ht] with u hu
  simp only [convertExpansion, hu, Function.comp_apply]

theorem convert_U_germ (A : Approximation) (L N i : ℕ) (ht : onStrip b t) (θ : ℝ) :
    (convertExpansion A L N).U b i =ᶠ[𝓝 (t,θ)] toSpace ∘ A.U L N (signedCell b t) i := by
  filter_upwards [(continuous_fst.continuousAt (x := (t,θ))).eventually (signedCell_local ht)]
    with u hu
  simp only [convertExpansion, hu, Function.comp_apply]

private theorem switching_eq (hχ : cutoff χ) (ht : onStrip b t) :
    switching (makeSeed hχ) (signedCell b t) t = IndependentApproximation.s χ b t := by
  rw [← IndependentApproximation.s_extendCutoff_eq χ ht]
  cases b with
  | none => rfl
  | some j =>
    by_cases h : 0 ≤ t
    · simp only [signedCell, if_pos h, switching, IndependentApproximation.s, abs_of_nonneg h]
      rfl
    · simp only [signedCell, if_neg h, switching, IndependentApproximation.s,
        abs_of_nonpos (le_of_not_ge h)]
      rfl

theorem velocity_eq (hχ : cutoff χ) (hl : balanced lam) (hc : 0 < c) (hc1 : c < 1)
    (ht : 0 < Ω) (hb : onStrip b t) (θ : ℝ) :
    toSpace (velocity ⟨makeSeed hχ, Ω, c, normalFrame, signedCell b t⟩ t θ) =
      IndependentApproximation.V c Ω χ lam b t θ := by
  let g : Geometry := ⟨makeSeed hχ, Ω, c, normalFrame, signedCell b t⟩
  have ha : Admissible g.seed g.speed g.c g.E := admissible _ ht hc hc1
  have hψ : IndependentApproximation.ψ lam (IndependentApproximation.s χ b t) θ =
      IndependentApproximation.ψ IndependentApproximation.balanceRoot
        (IndependentApproximation.s χ b t) θ := by
    unfold IndependentApproximation.ψ
    rw [hl.eqOn_balanceRoot (hχ.s_mem hb)]
  change toSpace (velocity g t θ) = _
  rw [velocity, radius_eq ha t]
  simp only [g, switching_eq hχ hb, IndependentApproximation.V, hψ]
  ext i
  change (_ : V 4) i = _
  fin_cases i <;>
    simp [liftVec, normalFrame, rotate, unitLoop, basis, IndependentApproximation.a,
      EuclideanSpace.single_apply, Real.cos_add, Real.sin_add]

private theorem first_derivative (hχ : cutoff χ) (hl : balanced lam) (hc : 0 < c) (hc1 : c < 1)
    (ht : 0 < Ω) {A : Approximation} {L N : ℕ}
    (hA : Expansion (makeSeed hχ) Ω c normalFrame A L N)
    (hb : onStrip b t) (θ : ℝ) :
    deriv (fun y => (convertExpansion A L N).U b 1 (t,y)) θ =
      IndependentApproximation.V c Ω χ lam b t θ := by
  let g : Geometry := ⟨makeSeed hχ, Ω, c, normalFrame, signedCell b t⟩
  have ha : Admissible g.seed g.speed g.c g.E := admissible _ ht hc hc1
  have he : (fun y => (convertExpansion A L N).U b 1 (t,y)) =
      toSpace ∘ primitive (velocity g t) := by
    funext y
    change toSpace (A.U L N (signedCell b t) 1 (t,y)) = _
    rw [hA.first _ _ (signedCell_belongs hb)]
    change toSpace (primitive (fun u => velocity g t u - projectedV g t) y) = _
    simp only [projectedV_zero ha, sub_zero, Function.comp_apply]
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)
  have hvel : velocity g t = e ∘ IndependentApproximation.V c Ω χ lam b t := by
    funext y
    exact congrArg e (velocity_eq hχ hl hc hc1 ht hb y)
  have hcont : Continuous (velocity g t) := hvel.symm ▸
    e.continuous.comp (IndependentApproximation.V_contDiff_angle c Ω χ lam b t).continuous
  rw [he, (toSpace.hasFDerivAt.comp_hasDerivAt θ (primitive_hasDerivAt hcont θ)).deriv]
  exact velocity_eq hχ hl hc hc1 ht hb θ

private theorem toSpace_e₁ : toSpace e₁ = basis 0 := by
  ext i
  change e₁ i = _
  fin_cases i <;> simp [basis, e₁, EuclideanSpace.single_apply]

theorem convert_slow_derivative {A : Approximation} {L N : ℕ}
    (hA : ContDiff ℝ ∞ (A.slow L N)) (t : ℝ) :
    deriv (convertExpansion A L N).curve t = toSpace (deriv (A.slow L N) t) :=
  (toSpace.hasFDerivAt.comp_hasDerivAt t ((hA.differentiable (by simp) t).hasDerivAt)).deriv

/-- All pointwise identities of the ansatz, including the zero mean,
periodicity and exact first angular derivative, for the same family. -/
theorem ansatz_of_expansion (hχ : cutoff χ) (hl : balanced lam)
    (hc : 0 < c) (hc1 : c < 1) (ht : 0 < Ω) (A : Approximation) (L N : ℕ)
    (hA : Expansion (makeSeed hχ) Ω c normalFrame A L N)
    (hplan : ∀ cell i t, A.m L N cell i t 2 = 0 ∧ A.m L N cell i t 3 = 0) :
    IndependentApproximation.ansatz c Ω χ lam L N (convertExpansion A L N) := by
  refine ⟨hA.smooth,toSpace.contDiff.comp hA.smoothSlow,?_,?_⟩
  · change toSpace (A.slow L N 0) = Γ c 0
    simp [hA.initial, gamma]
  intro b t hb
  let cell := signedCell b t
  have hm : belongs cell t := signedCell_belongs hb
  have hk : (N : ℝ) * multiplier cell = IndependentApproximation.k N b := by
    rw [IndependentApproximation.k, signedCell_multiplier]
  have hz : inverseFrequency N cell = IndependentApproximation.z N b := by
    rw [inverseFrequency, Nat.cast_mul, hk, IndependentApproximation.z]
  refine ⟨?_,?_,?_,first_derivative hχ hl hc hc1 ht hA hb⟩
  · intro x
    change A.F L N (t,x) = toSpace (A.slow L N t) + (c*x) • basis 0 +
      ∑ i ∈ Finset.Icc 1 L, (IndependentApproximation.z N b ^ i) •
        toSpace (A.U L N cell i (t, IndependentApproximation.k N b * x))
    have hpos := hA.position cell (t,x) hm
    change A.F L N (t,x) = toSpace (A.slow L N t + (c*x) • e₁ +
      ∑ i ∈ Finset.Icc 1 L, ((N : ℝ) * multiplier cell)⁻¹ ^ i •
        A.U L N cell i (t, N * multiplier cell * x)) at hpos
    rw [hpos, hk, map_add, map_add, map_sum]
    simp only [map_smul, toSpace_e₁, IndependentApproximation.z]
  · rw [convert_slow_derivative hA.smoothSlow, hA.slowVelocity cell t hm, hz,
      map_add, map_sum]
    simp only [map_smul]
    rfl
  · intro i hi
    have hU (θ : ℝ) : ContDiffAt ℝ ∞ (A.U L N cell i) (t,θ) :=
      hA.regularU cell i hi _ hm
    refine ⟨(toSpace.contDiff.contDiffAt.comp t (hA.regularM cell i hi _ hm)).congr_of_eventuallyEq
      (convert_m_germ A L N i hb), hplan cell i t, ?_, ?_, ?_⟩
    · intro θ
      exact (toSpace.contDiff.contDiffAt.comp (t,θ) (hU θ)).congr_of_eventuallyEq
        (convert_U_germ A L N i hb θ)
    · exact fun θ => congrArg toSpace (hA.periodic cell i hi t hm θ)
    · let f := fun θ => A.U L N cell i (t,θ)
      have hf : Continuous f := continuous_iff_continuousAt.mpr fun θ =>
        (hU θ).continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt
      have hmean : mean f = 0 := hA.zeroMean cell i hi t hm
      unfold mean at hmean
      change (∫ θ in (0:ℝ)..2*Real.pi, toSpace (f θ)) = 0
      rw [toSpace.intervalIntegral_comp_comm (hf.intervalIntegrable ..),
        (smul_eq_zero.mp hmean).resolve_left (by positivity), map_zero]

end HyperbolicPlane.Profiles.Planar
