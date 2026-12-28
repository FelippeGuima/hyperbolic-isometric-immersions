import HyperbolicPlane.ProjectorModel

/-! Uniform invertibility of the averaged normal projector over the compact parameters of §3.1. -/
noncomputable section
open scoped ContDiff Matrix
namespace HyperbolicPlane.Profiles

private abbrev Params := (ℝ × V 2) × ℝ

def modelMean (A : ℝ) (q : (ℝ × V 2) × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => mean (fun u => modelProjector A q.1.1 q.1.2 q.2 u i j)

private theorem modelMean_periodic (A s : ℝ) (η : V 2) :
    Function.Periodic (fun r => modelMean A ((s,η),r)) (2*Real.pi) := by
  intro r
  ext i j
  unfold modelMean
  apply congrArg mean
  funext u
  simp [modelProjector,angularDirection,rotate,Real.cos_add_two_pi,Real.sin_add_two_pi]

private theorem modelMean_continuous {A : ℝ} (hA : 4*Real.pi < A) {K : Set Params}
    (hK : ∀ q ∈ K, dot q.1.2 q.1.2 ≤ (1/4:ℝ)^2) :
    ContinuousOn (modelMean A) K := by
  rw [continuousOn_iff_continuous_restrict]
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun q : K => mean (fun u => modelProjector A q.1.1.1 q.1.1.2 q.1.2 u i j))
  unfold mean
  apply continuous_const.smul
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  let w := fun p : K × ℝ => reparametrized A p.1.1.1.1 p.1.1.1.2 p.2
  have hw : Continuous w := continuous_iff_continuousAt.mpr fun x => by
    exact (reparametrized_param_smoothAt hA (x.1.1.1,x.2) (hK x.1.1 x.1.2)).continuousAt.comp (f := fun p : K × ℝ => (p.1.1.1,p.2))
      (show ContinuousAt (fun p : K × ℝ => (p.1.1.1,p.2)) x by fun_prop)
  let n := fun p : K × ℝ => rotate p.1.1.2 (w p)
  have hn (k : Fin 2) : Continuous (fun p => n p k) := by
    fin_cases k <;> simp [n,rotate] <;> fun_prop
  exact continuous_const.sub ((hn i).mul (hn j))

/-- One positive determinant margin works for the full real rotation and all admissible
switches and biases. It depends only on the fixed amplitude. -/
theorem modelMean_margin {A : ℝ} (hA : 4*Real.pi < A) :
    ∃ δ > (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ η : V 2, dot η η ≤ (1/4:ℝ)^2 →
      ∀ r, δ ≤ |(modelMean A ((s,η),r)).det| := by
  let disk := Metric.closedBall (0 : V 2) 1 ∩ {η | dot η η ≤ (1/4:ℝ)^2}
  let K : Set Params := (Set.Icc (0:ℝ) 1 ×ˢ disk) ×ˢ Set.Icc (0:ℝ) (2*Real.pi)
  have hd : IsCompact disk := (isCompact_closedBall _ _).inter_right (isClosed_le
    (by unfold dot; fun_prop) continuous_const)
  have hK : IsCompact K := (isCompact_Icc.prod hd).prod isCompact_Icc
  have h0 : ((0,(0 : V 2)),0) ∈ K := by
    refine ⟨⟨⟨le_rfl,zero_le_one⟩,Metric.mem_closedBall.mpr (by simp),?_⟩,le_rfl,by positivity⟩
    simp [dot]
  have hc := modelMean_continuous hA (K := K) (fun _ h => h.1.2.2)
  have hc' : ContinuousOn (fun q => |(modelMean A q).det|) K :=
    continuous_abs.comp_continuousOn (by fun_prop)
  obtain ⟨q,hq,hmin⟩ := hK.exists_isMinOn ⟨_,h0⟩ hc'
  have hu : IsUnit (modelMean A q) := model_mean_isUnit hA .. 
  refine ⟨_,abs_pos.mpr (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)),?_⟩
  intro s hs η hη r
  obtain ⟨u,hm,he⟩ := (modelMean_periodic A s η).exists_mem_Ico₀ Real.two_pi_pos r
  change modelMean A ((s,η),r) = modelMean A ((s,η),u) at he
  rw [he]
  apply hmin
  refine ⟨⟨hs,Metric.mem_closedBall.mpr ?_,hη⟩,hm.1,hm.2.le⟩
  rw [dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  change |η i| ≤ 1
  apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs]
  have hh : η i * η i ≤ dot η η := Finset.single_le_sum (f := fun j => η j * η j)
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  nlinarith only [hh,hη]

end HyperbolicPlane.Profiles
