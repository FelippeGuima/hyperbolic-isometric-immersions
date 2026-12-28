import HyperbolicPlane.ProjectorMargin

/-! The actual real periodic angular lift and its compact parameter derivative bound in §5. -/
noncomputable section
open Set Function Real
open scoped ContDiff Topology
namespace HyperbolicPlane.Profiles

def baseAngle (A s u : ℝ) : ℝ := A*((1-s)*cos u+s*cos (2*u))

def profilePhase (A s : ℝ) (η : V 2) (θ : ℝ) : ℝ :=
  baseAngle A s (invFun (angleLift A s (tilt A s η)) θ)

theorem reparametrized_eq_phase (A s : ℝ) (η : V 2) (θ : ℝ) :
    reparametrized A s η θ = ![cos (profilePhase A s η θ),sin (profilePhase A s η θ)] := rfl

theorem profilePhase_periodic (A s : ℝ) (η : V 2) : Periodic (profilePhase A s η) (2*Real.pi) := by
  let ℓ := tilt A s η
  let τ := angleLift A s ℓ
  have hr : RightInverse (invFun τ) τ := rightInverse_invFun (angleLift_bijective A s ℓ).2
  intro θ
  have he : invFun τ (θ+2*Real.pi) = invFun τ θ + 2*Real.pi := by
    apply (angleLift_bijective A s ℓ).1
    change τ (invFun τ (θ+2*Real.pi)) = angleLift A s ℓ (invFun τ θ+2*Real.pi)
    rw [hr,angleLift_add_period]; exact congrArg (·+2*Real.pi) (hr θ).symm
  change baseAngle A s (invFun τ (θ+2*Real.pi)) = baseAngle A s (invFun τ θ)
  rw [he]
  simp only [baseAngle,cos_add_two_pi,show 2*(invFun τ θ+2*Real.pi)=(2*invFun τ θ+2*Real.pi)+2*Real.pi by ring]

theorem profilePhase_analytic (A s : ℝ) (η : V 2) (θ : ℝ) : AnalyticAt ℝ (profilePhase A s η) θ := by
  let ℓ := tilt A s η
  let τ := angleLift A s ℓ
  let iso := (angleLift_strictMono A s ℓ).orderIsoOfSurjective _ (angleLift_bijective A s ℓ).2
  have hinv : invFun τ = iso.symm := by
    funext y
    apply (angleLift_bijective A s ℓ).1
    exact (rightInverse_invFun (angleLift_bijective A s ℓ).2 y).trans (iso.apply_symm_apply y).symm
  have hb (z : ℝ) : AnalyticAt ℝ (baseAngle A s) z := by unfold baseAngle; fun_prop
  change AnalyticAt ℝ (baseAngle A s ∘ invFun τ) θ
  apply (hb _).comp
  rw [hinv]
  let h := iso.toHomeomorph.toOpenPartialHomeomorph
  apply h.analyticAt_symm (by simp [h]) (angleLift_analyticAt A s ℓ _)
  exact ((angleLift_hasDerivAt A s ℓ _).hasFDerivAt_equiv (density_pos ..).ne').fderiv

/-- The scalar lift has both a stationary point and a point of nonzero angular derivative,
including the joining templates s=0,1 and the closed bias boundary. -/
theorem profilePhase_derivative_alternatives {A s : ℝ} (hA : 4*Real.pi < A) (η : V 2) :
    (∃ θ ∈ Ioo (0:ℝ) (2*Real.pi), deriv (profilePhase A s η) θ = 0) ∧
      ∃ θ, deriv (profilePhase A s η) θ ≠ 0 := by
  let f := profilePhase A s η
  have hd : Differentiable ℝ f := fun θ => (profilePhase_analytic A s η θ).differentiableAt
  constructor
  · apply exists_deriv_eq_zero two_pi_pos hd.continuous.continuousOn
    simpa using ((profilePhase_periodic A s η) 0).symm
  · by_contra! hz
    have he := is_const_of_deriv_eq_zero hd hz
    let τ := angleLift A s (tilt A s η)
    have hi : LeftInverse (invFun τ) τ := leftInverse_invFun (angleLift_bijective A s _).1
    have hconst (u v : ℝ) : baseAngle A s u = baseAngle A s v := by
      have h := he (τ u) (τ v)
      change baseAngle A s (invFun τ (τ u)) = baseAngle A s (invFun τ (τ v)) at h
      simpa only [hi u,hi v] using h
    have ha : 0 < A := by linarith [pi_pos]
    have h₁ := hconst 0 Real.pi
    have h₂ := hconst 0 (Real.pi/2)
    simp [baseAngle,show 2*(Real.pi/2)=Real.pi by ring] at h₁ h₂
    nlinarith only [h₁,h₂,ha]

private abbrev P := ℝ × V 2
def phaseFn (A : ℝ) (q : P × ℝ) : ℝ := profilePhase A q.1.1 q.1.2 q.2

theorem phase_param_smoothAt {A : ℝ} (hA : 4*Real.pi < A) (q : P × ℝ) (hq : dot q.1.2 q.1.2 ≤ (1/4:ℝ)^2) :
    ContDiffAt ℝ ∞ (phaseFn A) q := by
  have ht := (tilt_smoothAt_all_switches hA q.1 hq).comp q contDiffAt_fst
  have hs : ContDiffAt ℝ ∞ (fun x : P × ℝ => x.1.1) q := by fun_prop
  let args := fun x : P × ℝ => ((x.1.1, tilt A x.1.1 x.1.2),x.2)
  have hi := (angleInverse_param_smooth A).contDiffAt.comp q ((hs.prodMk ht).prodMk contDiffAt_snd : ContDiffAt ℝ ∞ args q)
  have hb : ContDiff ℝ ∞ (fun x : ℝ × ℝ => baseAngle A x.1 x.2) := by unfold baseAngle; fun_prop
  exact hb.contDiffAt.comp q (hs.prodMk hi)

theorem phase_parameter_bound {A : ℝ} (hA : 4*Real.pi < A) :
    ∃ B > (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, ∀ η : V 2, dot η η ≤ (1/4:ℝ)^2 → ∀ θ : ℝ,
      ‖fderiv ℝ (fun q : ℝ × V 2 => profilePhase A q.1 q.2 θ) (s,η)‖ ≤ B := by
  let K := (((Icc (0:ℝ) 1) ×ˢ (Metric.closedBall (0:V 2) 1 ∩ {η | dot η η ≤ (1/4:ℝ)^2})) ×ˢ Icc (0:ℝ) (2*Real.pi))
  have hK : IsCompact K := (isCompact_Icc.prod ((isCompact_closedBall ..).inter_right (isClosed_le (by unfold dot; fun_prop) continuous_const))).prod isCompact_Icc
  have hc : ContinuousOn (fderiv ℝ (phaseFn A)) K := fun q hq =>
    ((phase_param_smoothAt hA q hq.1.2.2).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hc
  let I := ContinuousLinearMap.inl ℝ P ℝ
  refine ⟨max 1 C * (‖I‖+1),mul_pos (zero_lt_one.trans_le (le_max_left ..)) (by positivity),fun s hs η hη θ => ?_⟩
  have per : Periodic (fun u (q : P) => profilePhase A q.1 q.2 u) (2*Real.pi) :=
    fun u => funext fun q => profilePhase_periodic A q.1 q.2 u
  obtain ⟨u,hu,he⟩ := per.exists_mem_Ico₀ two_pi_pos θ
  change (fun q : P => profilePhase A q.1 q.2 θ) = (fun q : P => profilePhase A q.1 q.2 u) at he
  rw [he]
  have hnorm : ‖η‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
    have hh : η i * η i ≤ dot η η := Finset.single_le_sum (f := fun j => η j * η j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    change |η i| ≤ 1; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (η i-1),sq_nonneg (η i+1)]
  have hm : ((s,η),u) ∈ K := ⟨⟨hs,by simpa using hnorm,hη⟩,hu.1,hu.2.le⟩
  have hd : HasFDerivAt (fun q : P => (q,u)) I (s,η) := (hasFDerivAt_id _).prodMk (hasFDerivAt_const u _)
  have heq := ((phase_param_smoothAt hA ((s,η),u) hη).differentiableAt (by simp)).hasFDerivAt.comp (s,η) hd
  change ‖fderiv ℝ (phaseFn A ∘ (fun q : P => (q,u))) (s,η)‖ ≤ _
  rw [heq.fderiv]
  exact ((fderiv ℝ (phaseFn A) ((s,η),u)).opNorm_comp_le I).trans
    (mul_le_mul ((hC _ hm).trans (le_max_right ..)) (by linarith) (norm_nonneg I) (le_trans zero_le_one (le_max_left ..)))

end HyperbolicPlane.Profiles
