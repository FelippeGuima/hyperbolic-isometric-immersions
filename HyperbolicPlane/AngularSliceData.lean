import HyperbolicPlane.LeadingCurlSlices

/-! Finite-dimensional data determining an entire limiting angular slice in §5.2. -/
noncomputable section
open Real Set
open scoped ContDiff Matrix
namespace HyperbolicPlane.Profiles

/-- Switch and bias, their time derivatives, the target connection coefficient κ,
and the eight columns Y,C,D/a_c,D'/a_c,H₀,H₁,H₀',H₁'. The rotated and normalized
normal columns H₀,H₁ already include the factor R/a_c. -/
abbrev AngularSlice := (ℝ × V 2) × (ℝ × V 2) × ℝ × (Fin 8 → V 4)

namespace AngularSlice

def column (q : AngularSlice) (i : Fin 8) := q.2.2.2 i
def admissible (q : AngularSlice) := dot q.1.2 q.1.2 ≤ (1/4:ℝ)^2
def angle (A : ℝ) (q : AngularSlice) (θ : ℝ) := profilePhase A q.1.1 q.1.2 θ
def angleTime (A : ℝ) (q : AngularSlice) (θ : ℝ) := fderiv ℝ (phaseFn A) (q.1,θ) (q.2.1,0)
def angleFast (A : ℝ) (q : AngularSlice) (θ : ℝ) := fderiv ℝ (phaseFn A) (q.1,θ) (0,1)

def normal (q : AngularSlice) (a : ℝ) : V 4 := (-sin a) • q.column 4 + cos a • q.column 5
def tangent (q : AngularSlice) (a : ℝ) : V 4 := q.column 2 + cos a • q.column 4 + sin a • q.column 5
def tangentTime (q : AngularSlice) (a v : ℝ) : V 4 :=
  q.column 3 + cos a • q.column 6 + sin a • q.column 7 + v • q.normal a
def tangentFast (q : AngularSlice) (a w : ℝ) : V 4 := w • q.normal a

def frame (A : ℝ) (q : AngularSlice) (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let a := angle A q θ
  ![q.column 0,q.column 1,q.tangent a,q.tangentTime a (angleTime A q θ)]

def coeff (A : ℝ) (q : AngularSlice) (θ : ℝ) : V 4 := (frame A q θ).transpose⁻¹ *ᵥ
  -q.tangentFast (angle A q θ) (angleFast A q θ)

theorem angleTime_eq {A : ℝ} (hA : 4*Real.pi < A) (q : AngularSlice) (hq : admissible q) (θ : ℝ) :
    angleTime A q θ = fderiv ℝ (fun p : ℝ × V 2 => profilePhase A p.1 p.2 θ) q.1 q.2.1 := by
  have h := (phase_param_smoothAt hA (q.1,θ) hq).differentiableAt (by simp)
  have hd := h.hasFDerivAt.comp q.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1 θ)
  exact congrArg (fun L : (ℝ × V 2) →L[ℝ] ℝ => L q.2.1) hd.fderiv.symm

theorem angleFast_eq {A : ℝ} (hA : 4*Real.pi < A) (q : AngularSlice) (hq : admissible q) (θ : ℝ) :
    angleFast A q θ = deriv (angle A q) θ := by
  have h := (phase_param_smoothAt hA (q.1,θ) hq).differentiableAt (by simp)
  exact (h.hasFDerivAt.comp_hasDerivAt θ ((hasDerivAt_const θ q.1).prodMk (hasDerivAt_id θ))).deriv.symm

private theorem coeff_regular {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : WithTop ℕ∞}
    {q : P → AngularSlice} {a v w : P → ℝ} {p : P}
    (hq : ContDiffAt ℝ n q p) (ha : ContDiffAt ℝ n a p) (hv : ContDiffAt ℝ n v p) (hw : ContDiffAt ℝ n w p) :
    let B : P → Matrix (Fin 4) (Fin 4) ℝ := fun x => Matrix.transpose (![ (q x).column 0,(q x).column 1,(q x).tangent (a x),
      (q x).tangentTime (a x) (v x)] : Matrix (Fin 4) (Fin 4) ℝ)
    let Z := fun x => -(q x).tangentFast (a x) (w x)
    (∀ i j, ContDiffAt ℝ n (fun x => B x i j) p) ∧
      ((B p).det ≠ 0 → ∀ i, ContDiffAt ℝ n (fun x => ((B x)⁻¹ *ᵥ Z x) i) p) := by
  intro B Z
  have hcol (i) : ContDiffAt ℝ n (fun x => (q x).column i) p := by unfold column; fun_prop
  have hnrm : ContDiffAt ℝ n (fun x => (q x).normal (a x)) p := by
    unfold normal; exact (ha.sin.neg.smul (hcol 4)).add (ha.cos.smul (hcol 5))
  have hT : ContDiffAt ℝ n (fun x => (q x).tangent (a x)) p :=
    ((hcol 2).add (ha.cos.smul (hcol 4))).add (ha.sin.smul (hcol 5))
  have hM : ContDiffAt ℝ n (fun x => (q x).tangentTime (a x) (v x)) p :=
    (((hcol 3).add (ha.cos.smul (hcol 6))).add (ha.sin.smul (hcol 7))).add (hv.smul hnrm)
  have hZ : ContDiffAt ℝ n Z p := (hw.smul hnrm).neg
  have hB (i j : Fin 4) : ContDiffAt ℝ n (fun x => B x i j) p := by
    fin_cases j
    · exact contDiffAt_pi.mp (hcol 0) i
    · exact contDiffAt_pi.mp (hcol 1) i
    · exact contDiffAt_pi.mp hT i
    · exact contDiffAt_pi.mp hM i
  refine ⟨hB,fun hd i => ?_⟩
  have det_reg (T : P → Matrix (Fin 4) (Fin 4) ℝ) (h : ∀ i j, ContDiffAt ℝ n (fun x => T x i j) p) :
      ContDiffAt ℝ n (fun x => (T x).det) p := by
    simp only [Matrix.det_apply']; exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun j _ => h (σ j) j)
  have ih (j : Fin 4) : ContDiffAt ℝ n (fun x => (B x)⁻¹ i j) p := by
    simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,Matrix.adjugate_apply]
    apply ((det_reg B hB).inv hd).mul
    apply det_reg
    intro k m
    by_cases hk : k=j
    · subst k; simp only [Matrix.updateRow_self]; exact contDiffAt_const
    · simpa [Matrix.updateRow_ne hk] using hB k m
  exact ContDiffAt.sum (s := Finset.univ) fun j _ => (ih j).mul (contDiffAt_pi.mp hZ j)

private theorem phase_regular {A : ℝ} (hA : 4*Real.pi < A) (p : AngularSlice × ℝ) (hp : p.1.admissible) :
    ContDiffAt ℝ ∞ (fun z : AngularSlice × ℝ => angle A z.1 z.2) p ∧
    ContDiffAt ℝ ∞ (fun z : AngularSlice × ℝ => angleTime A z.1 z.2) p ∧
    ContDiffAt ℝ ∞ (fun z : AngularSlice × ℝ => angleFast A z.1 z.2) p := by
  let b := fun z : AngularSlice × ℝ => (z.1.1,z.2)
  have hb : ContDiff ℝ ∞ b := by dsimp [b]; fun_prop
  have h := phase_param_smoothAt hA (b p) hp
  have hD := (h.fderiv_right (m := ∞) (by simp)).comp p hb.contDiffAt
  exact ⟨h.comp p hb.contDiffAt,hD.clm_apply (show ContDiffAt ℝ ∞ (fun z : AngularSlice × ℝ => (z.1.2.1,(0:ℝ))) p by fun_prop),hD.clm_apply contDiffAt_const⟩

theorem frame_smoothAt {A : ℝ} (hA : 4*Real.pi < A) (p : AngularSlice × ℝ) (hp : p.1.admissible) (i j : Fin 4) :
    ContDiffAt ℝ ∞ (fun x : AngularSlice × ℝ => frame A x.1 x.2 i j) p := by
  obtain ⟨ha,hv,hw⟩ := phase_regular hA p hp
  exact (coeff_regular (q := Prod.fst) contDiffAt_fst ha hv hw).1 j i

theorem coeff_smoothAt {A : ℝ} (hA : 4*Real.pi < A) (p : AngularSlice × ℝ) (hp : p.1.admissible)
    (hd : (frame A p.1 p.2).det ≠ 0) (i : Fin 4) :
    ContDiffAt ℝ ∞ (fun x : AngularSlice × ℝ => coeff A x.1 x.2 i) p := by
  obtain ⟨ha,hv,hw⟩ := phase_regular hA p hp
  exact (coeff_regular (q := Prod.fst) contDiffAt_fst ha hv hw).2 (by simpa [frame] using hd) i

theorem coeff_analytic {A : ℝ} (hA : 4*Real.pi < A) (q : AngularSlice) (hq : q.admissible) (θ : ℝ)
    (hd : (frame A q θ).det ≠ 0) (i : Fin 4) : AnalyticAt ℝ (fun z => coeff A q z i) θ := by
  have ha : AnalyticAt ℝ (angle A q) θ := profilePhase_analytic .. 
  have hv : AnalyticAt ℝ (angleTime A q) θ := (profilePhase_param_deriv_analytic hA q.1.1 q.1.2 hq q.2.1 θ).congr
    (Filter.Eventually.of_forall fun z => (angleTime_eq hA q hq z).symm)
  have hw : AnalyticAt ℝ (angleFast A q) θ := ha.deriv.congr (Filter.Eventually.of_forall fun z => (angleFast_eq hA q hq z).symm)
  exact ((coeff_regular (q := fun _ : ℝ => q) contDiffAt_const (ha.contDiffAt (n := ω)) hv.contDiffAt hw.contDiffAt).2
    (by simpa [frame] using hd) i).analyticAt

end AngularSlice
end HyperbolicPlane.Profiles
