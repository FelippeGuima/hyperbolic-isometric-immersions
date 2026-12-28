import Review.IndependentInverse

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped ContDiff RealInnerProductSpace

noncomputable section
namespace IndependentInverse

theorem orderZeroCounts : Fintype.card (Multi 0) = 1 ∧
    Fintype.card (PositiveMulti 0) = 0 := by decide

theorem orderOneCounts : Fintype.card (Multi 1) = 3 ∧
    Fintype.card (JetIndex 1) = 8 := by decide

theorem orderTwoCounts : Fintype.card (Multi 2) = 6 ∧
    Fintype.card (JetIndex 2) = 20 := by decide

theorem directions (p : Plane) : Dt id p = (1, (0 : ℝ)) ∧ Dx id p = (0, (1 : ℝ)) := by
  simp [Dt, Dx, fderiv_id]

theorem centralWeight (x : ℝ) : W 1 (0, x) = 6561 := by norm_num [W]

theorem joins : onStrip 0 h₀ ∧ onStrip 1 h₀ ∧ onStrip 1 (2*h₀) ∧ onStrip 2 (2*h₀) := by
  have h : 0 < h₀ := by unfold h₀; positivity
  simp only [onStrip, abs_of_pos h, abs_of_pos (show 0 < 2*h₀ by positivity)]
  norm_num
  all_goals constructor <;> linarith

theorem firstFrequencies : frequency 5 0 = 5 ∧ frequency 5 1 = 5 ∧ frequency 5 2 = 10 := by
  norm_num [frequency]

theorem stripFrequencyPos (N s : ℕ) (hN : 1 ≤ N) : 0 < frequency N s := by
  cases s <;> unfold frequency <;> positivity

theorem radiusPos {c : ℝ} (hc : 0 < c) (hc' : c < 1) (t : ℝ) : 0 < radius c t := by
  unfold radius
  exact Real.sqrt_pos.mpr (by nlinarith [Real.one_le_cosh t])

theorem twistAtCenter (c : ℝ) (χ root : ℝ → ℝ) (Ω : ℝ)
    (h : twistBound c χ root Ω) :
    3 < Real.sqrt (1 - c ^ 2) * Ω := by
  have h₀pos : 0 < h₀ := by unfold h₀; positivity
  have h' := h 0 (0, 0) (by simpa [onStrip] using h₀pos.le)
  let g := fun θ => ψ root 0 θ
  have hg : DifferentiableAt ℝ g 0 := by
    unfold g ψ wave
    apply DifferentiableAt.const_mul
    apply DifferentiableAt.arctan
    fun_prop
  have ha := (hasFDerivAt_fst (𝕜 := ℝ) (p := ((0, 0) : Plane))).const_smul Ω
  have hb := hg.hasFDerivAt.comp ((0, 0) : Plane) (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0, 0) : Plane)))
  have hf : Dt (phase χ root Ω 0) (0, 0) = Ω := by
    change fderiv ℝ ((Ω • (Prod.fst : Plane → ℝ)) + (g ∘ Prod.snd)) (0, 0) (1, 0) = Ω
    rw [(ha.add hb).fderiv]
    simp
  simpa [radius, hf] using h'

/-- For the bound used in the proof, a speed chosen before c cannot work
uniformly as c approaches one. -/
theorem noUniformTwist (Ω : ℝ) (hΩ : 0 < Ω) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ χ root, ¬ twistBound c χ root Ω := by
  let d := Real.sqrt (1 + Ω^2)
  have hd : 0 < d := by unfold d; positivity
  have hsq : d^2 = 1 + Ω^2 := Real.sq_sqrt (by positivity)
  have hlt : Ω < d := by nlinarith
  let c := Ω / d
  have hc : 0 < c := div_pos hΩ hd
  have hc' : c < 1 := (div_lt_one hd).mpr hlt
  have hcsq : c^2 * (1 + Ω^2) = Ω^2 := by
    rw [← hsq]
    unfold c
    field_simp
  refine ⟨c, hc, hc', ?_⟩
  intro χ root h
  have h' := twistAtCenter c χ root Ω h
  have hsmall : (Real.sqrt (1 - c^2) * Ω)^2 = c^2 := by
    rw [mul_pow, Real.sq_sqrt (by nlinarith : 0 ≤ 1 - c^2)]
    nlinarith
  nlinarith

theorem orderZeroCurl (f : Surface) (p : Plane) : curlSum 0 f p = clearedCurl f p ^ 2 := by
  simp [curlSum]

theorem divisorBound.eventuallyRegular {q j : ℕ} {A : Coefficients q j} {F : Family}
    {E : ℝ} (h : divisorBound A F E) (L : ℕ) (hL : 4 ≤ L) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ p : Plane, regular A (jet j (F L N) p) := by
  obtain ⟨cL, hcL, N₀, hN₀, bnd⟩ := h L hL
  refine ⟨N₀, hN₀, ?_⟩
  intro N hN p σ i r
  apply abs_pos.mp
  have hN' : 0 < N := by omega
  have hW : 0 < W N p := by unfold W; have := Real.cosh_pos p.1; positivity
  exact lt_of_lt_of_le (mul_pos hcL (Real.rpow_pos_of_pos hW _)) (bnd N hN p σ i r)

def zeroOperator : Coefficients 0 1 := fun _ _ _ => ⟨0, 1⟩

theorem denominatorOne (F : Family) : divisorBound zeroOperator F 0 := by
  intro L _
  refine ⟨1, by norm_num, 1, le_rfl, ?_⟩
  intros
  simp [divisor, zeroOperator]

theorem zeroOperatorFails : ¬isRightInverse zeroOperator := by
  intro h
  have hf : ContDiff ℝ ∞ (fun _ : Plane => (0 : Ambient)) := contDiff_const
  have hh : ContDiff ℝ ∞ (fun _ : Plane => ![(1 : ℝ), 0, 0]) := contDiff_const
  have heq := h _ _ hf hh (0, 0) (by simp [regular, divisor, zeroOperator])
  have hentry := congrFun heq 0
  simp [metricVariation, Dt] at hentry

#check @proposition51
#check @lemma52
#print axioms noUniformTwist
#print axioms proposition51
#print axioms lemma52
#print axioms typeConclusion.estimate
#print axioms divisorBound.eventuallyRegular
#print axioms zeroOperatorFails
end IndependentInverse
