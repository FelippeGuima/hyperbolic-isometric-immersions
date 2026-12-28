import HyperbolicPlane.AngularFamilies

/-! Compactness and a common finite angular order on the closed set of normalized slices. -/
noncomputable section
open Set Real
open scoped ContDiff Matrix
namespace HyperbolicPlane.Profiles.AngularSlice
open private phase_regular from HyperbolicPlane.AngularSliceData

def good (A δ μ : ℝ) (q : AngularSlice) : Prop := ∀ θ,
  let a := angle A q θ
  let n := q.normal a
  δ ≤ |(frame A q θ).det| ∧ μ ≤ dot n n ∧ dot n (q.column 0) = 0 ∧ dot n (q.column 1) = 0 ∧ dot n (q.tangent a) = 0

private theorem slice_alternatives {A δ μ : ℝ} (hA : 4*Real.pi < A) (hδ : 0 < δ) (hμ : 0 < μ)
    (q : AngularSlice) (hq : q.admissible) (hg : good A δ μ q) :
    (∃ θ, coeff A q θ 3/2 = 0) ∧ ∃ θ, coeff A q θ 3/2 ≠ 0 := by
  have he (θ : ℝ) : coeff A q θ 3/2 = 0 ↔ deriv (angle A q) θ = 0 := by
    let F := frame A q θ
    let n := q.normal (angle A q θ)
    let a := angle A q θ
    let m := q.tangentTime a (angleTime A q θ)
    let v := coeff A q θ
    obtain ⟨H,Hn,hY,hC,hU⟩ := hg θ
    have hdet : IsUnit F.det := isUnit_iff_ne_zero.mpr (abs_pos.mp (hδ.trans_le H))
    have htn : dot n m ≠ 0 := by
      intro hz
      have hnull : F *ᵥ n = 0 := by
        funext i
        change dot (F i) n = 0
        rw [show dot (F i) n = dot n (F i) from dotProduct_comm ..]
        fin_cases i
        · exact hY
        · exact hC
        · exact hU
        · exact hz
      have hn : n = 0 := Matrix.mulVec_injective_of_isUnit (F.isUnit_iff_isUnit_det.mpr hdet)
        (hnull.trans (Matrix.mulVec_zero _).symm)
      change μ ≤ dot n n at Hn
      simp [hn,dot] at Hn
      linarith
    have Hrel : F.transpose *ᵥ v = -(angleFast A q θ • n) := by
      change F.transpose *ᵥ (F.transpose⁻¹ *ᵥ _) = _
      rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (by simpa using hdet),Matrix.one_mulVec]
      rfl
    have Hvec : F.transpose *ᵥ v = v 0 • q.column 0+v 1 • q.column 1+v 2 • q.tangent a+v 3 • m := by
      ext j; simp [F,frame,m,a,Matrix.mulVec,dotProduct,Fin.sum_univ_four,mul_comm]
    rw [Hvec] at Hrel
    have hs := congrArg (fun z => dot n z) Hrel
    have hadd (x y : V 4) : dot n (x+y)=dot n x+dot n y := dotProduct_add ..
    have hmul (x : V 4) (r : ℝ) : dot n (r • x)=r*dot n x := dotProduct_smul ..
    have hneg (x : V 4) : dot n (-x) = -dot n x := dotProduct_neg ..
    change dot n (q.column 0)=0 at hY
    change dot n (q.column 1)=0 at hC
    change dot n (q.tangent a)=0 at hU
    change μ ≤ dot n n at Hn
    dsimp only at hs
    simp only [hadd,hmul,hneg,hY,hC,hU,mul_zero,zero_add,angleFast_eq hA q hq] at hs
    change v 3/2 = 0 ↔ deriv (angle A q) θ = 0
    constructor
    · intro he
      have hh : v 3 = 0 := by linarith
      rw [hh,zero_mul,eq_comm,neg_eq_zero,mul_eq_zero] at hs
      exact hs.resolve_right (hμ.trans_le Hn).ne'
    · intro he
      rw [he,zero_mul,neg_zero,mul_eq_zero] at hs
      rw [hs.resolve_right htn,zero_div]
  obtain ⟨⟨x,_,hx⟩,z,hz⟩ := profilePhase_derivative_alternatives (s := q.1.1) hA q.1.2
  exact ⟨⟨x,(he x).2 hx⟩,⟨z,fun H => hz ((he z).1 H)⟩⟩

set_option maxHeartbeats 1000000 in
/-- Uniform finite order holds on every bounded family with closed bias and positive
limiting frame and normal margins. The tolerance admits perturbations of each jet. -/
theorem compact_slice_order {A δ μ : ℝ} (hA : 4*Real.pi < A) (B : ℝ) (hδ : 0 < δ) (hμ : 0 < μ) :
    ∃ J : ℕ, ∃ η > (0:ℝ), ∃ τ > (0:ℝ), ∀ q : AngularSlice, ‖q‖ ≤ B → q.admissible → good A δ μ q →
      ∀ θ ∈ Icc (0:ℝ) (2*Real.pi), ∀ v : ℕ → ℝ,
        (∀ j ≤ J, |iteratedDeriv j (leadingAngularCurl (fun z => coeff A q z 3/2)
          (fun z => coeff A q z 1) q.2.2.1) θ - v j| < τ) → η ≤ ∑ j ∈ Finset.range (J+1), (v j)^2 := by
  let D := Metric.closedBall (0:AngularSlice) B ∩ {q | q.admissible}
  have hD : IsCompact D := (isCompact_closedBall ..).inter_right (isClosed_le (by unfold dot; fun_prop) continuous_const)
  letI : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let K := {x : D | good A δ μ x.val}
  have hK : IsClosed K := by
    change IsClosed {q : D | ∀ θ, _}
    simp only [Set.setOf_forall]
    apply isClosed_iInter
    intro θ
    let P := fun q : D => (q.val,θ)
    have hP : Continuous P := continuous_subtype_val.prodMk continuous_const
    have hval (f : AngularSlice × ℝ → ℝ) (hf : ∀ q : D, ContDiffAt ℝ ∞ f (P q)) :
        Continuous (fun q : D => f (P q)) :=
      continuous_iff_continuousAt.mpr fun q => (hf q).continuousAt.comp hP.continuousAt
    have hF : Continuous (fun q : D => frame A q.val θ) := continuous_pi fun i => continuous_pi fun j =>
      hval _ (fun q => frame_smoothAt hA (P q) q.property.2 i j)
    have ha : Continuous (fun q : D => angle A q.val θ) := hval (fun p => angle A p.1 p.2)
      (fun q => (phase_regular hA (P q) q.property.2).1)
    have hcol (i : Fin 8) : Continuous (fun q : D => column q.val i) := by unfold column; fun_prop
    have hn : Continuous (fun q : D => normal q.val (angle A q.val θ)) := by unfold normal; fun_prop
    have ht : Continuous (fun q : D => tangent q.val (angle A q.val θ)) := by unfold tangent; fun_prop
    have hdot (f v : D → V 4) (hf : Continuous f) (hv : Continuous v) : Continuous (fun x => dot (f x) (v x)) := by
      unfold dot; fun_prop
    exact (isClosed_le continuous_const hF.matrix_det.abs).inter ((isClosed_le continuous_const (hdot _ _ hn hn)).inter
      ((isClosed_eq (hdot _ _ hn (hcol 0)) continuous_const).inter ((isClosed_eq (hdot _ _ hn (hcol 1)) continuous_const).inter
        (isClosed_eq (hdot _ _ hn ht) continuous_const))))
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let T := K × Set.Icc (0:ℝ) (2*Real.pi)
  let Q := fun s : T => s.1.val.val
  let θ := fun s : T => s.2.val
  let b := fun x : AngularSlice × ℝ => coeff A x.1 x.2 3/2
  let u := fun x : AngularSlice × ℝ => coeff A x.1 x.2 1
  let κ := fun q : AngularSlice => q.2.2.1
  have hq : Continuous Q := (continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst
  have hθ : Continuous θ := continuous_subtype_val.comp continuous_snd
  have H (s : T) (z : ℝ) : (frame A (Q s) z).det ≠ 0 := abs_pos.mp (hδ.trans_le (s.1.property z).1)
  have hb (s : T) (z : ℝ) : AnalyticAt ℝ (fun w => b (Q s,w)) z :=
    (coeff_analytic hA _ s.1.val.property.2 _ (H s z) 3).div analyticAt_const (by norm_num : (2:ℝ) ≠ 0)
  have hu (s : T) (z : ℝ) := coeff_analytic hA _ s.1.val.property.2 _ (H s z) 1
  have halt (s : T) := slice_alternatives hA hδ hμ (Q s) s.1.val.property.2 s.1.property
  obtain ⟨J,η,hη,τ,hτ,C⟩ := compact_leadingAngularCurl (P := T)
    (fun s z => b (Q s,z)) (fun s z => u (Q s,z)) (fun s => κ (Q s)) θ
    (fun s z _ => hb s z) (fun s z _ => hu s z) (fun s => (halt s).1) (fun s => (halt s).2)
    (leadingCurl_jet_continuous Q θ hq hθ b u κ
      (fun s z => (coeff_smoothAt hA (Q s,z) s.1.val.property.2 (H s z) 3).div_const 2)
      (fun s z => coeff_smoothAt hA (Q s,z) s.1.val.property.2 (H s z) 1) (fun _ => by dsimp [κ]; fun_prop))
  refine ⟨J,η,hη,τ,hτ,fun q hB hq' hg z hz => ?_⟩
  exact C (⟨⟨q,by exact ⟨Metric.mem_closedBall.mpr (by simpa using hB),hq'⟩⟩,hg⟩,⟨z,hz⟩)

private theorem periodic_deriv {f : ℝ → ℝ} {h : ℝ} (hf : Function.Periodic f h) :
    Function.Periodic (deriv f) h := by
  intro z
  rw [← deriv_comp_add_const f h z,show (fun x => f (x+h)) = f from funext hf]

theorem coeff_periodic {A : ℝ} (hA : 4*Real.pi < A) (q : AngularSlice) (hq : q.admissible) :
    Function.Periodic (coeff A q) (2*Real.pi) := by
  have hp := profilePhase_periodic A q.1.1 q.1.2
  have ht (z : ℝ) : angleTime A q (z+2*Real.pi) = angleTime A q z := by
    simp only [angleTime_eq hA q hq]
    exact congrArg (fun f : (ℝ × V 2) → ℝ => fderiv ℝ f q.1 q.2.1)
      (funext fun x => profilePhase_periodic A x.1 x.2 z)
  have hd (z : ℝ) : angleFast A q (z+2*Real.pi) = angleFast A q z := by
    simp only [angleFast_eq hA q hq]; exact periodic_deriv hp z
  intro z
  have ha : angle A q (z+2*Real.pi) = angle A q z := hp z
  simp only [coeff,frame,ha,ht z,hd z]

/-- The same finite order and tolerance work at every real angle, by periodicity
of all the limiting jets; the perturbing jet itself can be arbitrary. -/
theorem uniform_slice_order {A δ μ : ℝ} (hA : 4*Real.pi < A) (B : ℝ) (hδ : 0 < δ) (hμ : 0 < μ) :
    ∃ J : ℕ, ∃ η > (0:ℝ), ∃ τ > (0:ℝ), ∀ q : AngularSlice, ‖q‖ ≤ B → q.admissible → good A δ μ q →
      ∀ θ : ℝ, ∀ v : ℕ → ℝ,
        (∀ j ≤ J, |iteratedDeriv j (leadingAngularCurl (fun z => coeff A q z 3/2)
          (fun z => coeff A q z 1) q.2.2.1) θ - v j| < τ) → η ≤ ∑ j ∈ Finset.range (J+1), (v j)^2 := by
  obtain ⟨J,η,hη,τ,hτ,H⟩ := compact_slice_order hA B hδ hμ
  refine ⟨J,η,hη,τ,hτ,fun q hB hq hg θ v hv => ?_⟩
  let b := fun z => coeff A q z 3/2
  let u := fun z => coeff A q z 1
  let T := leadingAngularCurl b u q.2.2.1
  have hb : Function.Periodic b (2*Real.pi) := fun z => congrArg (fun w : V 4 => w 3/2) (coeff_periodic hA q hq z)
  have hu : Function.Periodic u (2*Real.pi) := fun z => congrFun (coeff_periodic hA q hq z) 1
  have ht : Function.Periodic T (2*Real.pi) := by
    intro z
    simp only [T,leadingAngularCurl,hb z,hu z,periodic_deriv hb z,periodic_deriv hu z,periodic_deriv (periodic_deriv hb) z]
  have hj (j : ℕ) : Function.Periodic (iteratedDeriv j T) (2*Real.pi) := by
    induction j with
    | zero => exact ht
    | succ j ih => rw [iteratedDeriv_succ]; exact periodic_deriv ih
  have hp : Function.Periodic (fun x j => iteratedDeriv j T x) (2*Real.pi) := fun z => funext fun j => hj j z
  obtain ⟨z,hz,he⟩ := hp.exists_mem_Ico₀ two_pi_pos θ
  exact H q hB hq hg z ⟨hz.1,hz.2.le⟩ v fun j h => by
    change |iteratedDeriv j T z - v j| < τ
    rw [← show iteratedDeriv j T θ = iteratedDeriv j T z from congrFun he j]
    exact hv j h

end HyperbolicPlane.Profiles.AngularSlice
