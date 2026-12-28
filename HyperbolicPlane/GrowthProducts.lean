import HyperbolicPlane.ProfileGrowth

/-! Product and slow-variable rules for the differentiated profile estimates. -/
noncomputable section
open scoped ContDiff
namespace HyperbolicPlane.Profiles.ProfileGrowth

private theorem ordered_add (w : List (Fin 2)) {f g : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    orderedJet w (f+g) = orderedJet w f + orderedJet w g := by
  induction w generalizing f g with
  | nil => rfl
  | cons i w ih =>
    have he : partialD i (f+g) = partialD i f + partialD i g := by
      funext p; simp [partialD, fderiv_add (hf.differentiable (by simp) p) (hg.differentiable (by simp) p)]
    simp only [orderedJet,he]
    exact ih ((hf.fderiv_right (by simp)).clm_apply contDiff_const)
      ((hg.fderiv_right (by simp)).clm_apply contDiff_const)

private theorem partial_mul {f g : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 2) :
    partialD i (f*g) = partialD i f * g + f * partialD i g := by
  funext p
  simp [partialD, fderiv_mul (hf.differentiable (by simp) p) (hg.differentiable (by simp) p),add_comm,mul_comm]

private theorem product_jet_bound (w : List (Fin 2)) {f g : Cell → Plane → ℝ}
    {d e : ℤ} (hf : ProfileGrowth d f) (hg : ProfileGrowth e g) :
    ∃ B > (0:ℝ), ∀ c p, belongs c p.1 → ‖orderedJet w (f c * g c) p‖ ≤ B*Real.cosh p.1^(d+e) := by
  induction w generalizing f g with
  | nil =>
    obtain ⟨A,hA,ha⟩ := hf.jets []
    obtain ⟨B,hB,hb⟩ := hg.jets []
    refine ⟨A*B,mul_pos hA hB,fun c p hc => ?_⟩
    change ‖f c p * g c p‖ ≤ _
    rw [norm_mul,zpow_add₀ (Real.cosh_pos _).ne']
    calc
      _ ≤ (A*Real.cosh p.1^d)*(B*Real.cosh p.1^e) :=
        mul_le_mul (ha c p hc) (hb c p hc) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  | cons i w ih =>
    obtain ⟨A,hA,ha⟩ := ih (hf.derivAxis i) hg
    obtain ⟨B,hB,hb⟩ := ih hf (hg.derivAxis i)
    refine ⟨A+B,add_pos hA hB,fun c p hc => ?_⟩
    rw [orderedJet, partial_mul (hf.smooth c) (hg.smooth c) i, ordered_add w (f := partialD i (f c) * g c) (g := f c * partialD i (g c))
      (((hf.derivAxis i).smooth c).mul (hg.smooth c)) ((hf.smooth c).mul ((hg.derivAxis i).smooth c)),
      Pi.add_apply,add_mul]
    exact (norm_add_le ..).trans (add_le_add (ha c p hc) (hb c p hc))

theorem mul {d e : ℤ} {f g : Cell → Plane → ℝ} (hf : ProfileGrowth d f) (hg : ProfileGrowth e g) :
    ProfileGrowth (d+e) (fun c => f c * g c) :=
  ⟨fun c => (hf.smooth c).mul (hg.smooth c),fun w => product_jet_bound w hf hg⟩

theorem dot {n : ℕ} {d e : ℤ} {f g : Cell → Plane → V n} (hf : ProfileGrowth d f) (hg : ProfileGrowth e g) :
    ProfileGrowth (d+e) (fun c p => Profiles.dot (f c p) (g c p)) :=
  sum Finset.univ _ fun i _ => (hf.component i).mul (hg.component i)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem timeLift {d : ℤ} {f : Cell → ℝ → E} (hf : ∀ c, ContDiff ℝ ∞ (f c))
    (hb : ∀ j : ℕ, ∃ B > (0:ℝ), ∀ c t, belongs c t → ‖iteratedDeriv j (f c) t‖ ≤ B*Real.cosh t^d) :
    ProfileGrowth d (fun c (p : Plane) => f c p.1) := by
  apply of_mixed (fun c => (hf c).comp contDiff_fst)
  intro j h
  obtain ⟨B,hB,H⟩ := hb j
  refine ⟨B,hB,fun c p hc => ?_⟩
  change ‖mixedD j h (fun q : Plane => f c q.1) p‖ ≤ _
  rw [mixedD_timeLift (hf c) j h]
  split_ifs
  · exact H c p.1 hc
  · change ‖(0:E)‖ ≤ _; rw [norm_zero]; positivity

/-- Each coordinate symbol may be estimated independently in a finite-dimensional profile. -/
theorem pi {n : ℕ} {d : ℤ} {f : Cell → Plane → V n}
    (hf : ∀ c, ContDiff ℝ ∞ (f c)) (hc : ∀ i, ProfileGrowth d (fun c p => f c p i)) :
    ProfileGrowth d f := by
  apply of_mixed hf
  intro j h
  choose B hB H using fun i => (hc i).mixed j h
  let A := ∑ i, B i
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => (hB i).le
  refine ⟨A+1,by linarith,fun c p hp => ?_⟩
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have he := congrFun (mixedD_clm (ContinuousLinearMap.proj i) (hf c) j h) p
  have hi : B i ≤ A := Finset.single_le_sum (f := B) (fun m _ => (hB m).le) (Finset.mem_univ i)
  calc
    _ = ‖mixedD j h (fun q => f c q i) p‖ := congrArg norm he.symm
    _ ≤ B i*Real.cosh p.1^d := H i c p hp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith : B i ≤ A+1) (zpow_nonneg (Real.cosh_pos _).le _)

end HyperbolicPlane.Profiles.ProfileGrowth
