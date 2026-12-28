import Manuscript.Planar.LeadingEstimates

/-! Removal of the angularly constant slow terms in (3.11) for the growth induction. -/
noncomputable section
open scoped ContDiff Interval
namespace HyperbolicPlane.Profiles.Planar
open HyperbolicPlane.Profiles.Planar.CollarRecursion

private theorem mean_finite_sum {n : Type*} (s : Finset n) (f : n → ℝ → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    mean (fun u => ∑ i ∈ s, f i u) = ∑ i ∈ s, mean (f i) := by
  unfold mean
  rw [intervalIntegral.integral_finset_sum (fun i hi => (hf i hi).intervalIntegrable ..),Finset.smul_sum]

private def dotRight (v : V 4) : V 4 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun w => dot v w
    map_add' := by intro a b; simp [dot,mul_add,Finset.sum_add_distrib]
    map_smul' := by intro r a; simp [dot,Finset.mul_sum,mul_left_comm] }

theorem mean_angle_derivative {f : Plane → V 4} (hf : SmoothProfile f) (t : ℝ) :
    mean (fun u => dx f (t,u)) = 0 := by
  have hder (u : ℝ) : HasDerivAt (fun x => f (t,x)) (dx f (t,u)) u :=
    (hf.smooth.differentiable (by simp) (t,u)).hasFDerivAt.comp_hasDerivAt u
      ((hasDerivAt_const u t).prodMk (hasDerivAt_id u))
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2*Real.pi)
    (fun u _ => hder u) (((hf.partial 1).smooth.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable ..)
  have he : f (t,2*Real.pi) = f (t,0) := by simpa using hf.periodic t 0
  unfold mean
  rw [hi,he,sub_self,smul_zero]

/-- Angular averaging kills the m_j part of Y_j paired against X_(i−j), because this
positive-degree fast coefficient is an exact derivative of a periodic profile. -/
theorem reduced_tx_mean {a : Coefficients} (ha : RegularCoefficients a) (i : ℕ) (t : ℝ) :
    mean (fun u => txSum a i (t,u)) =
      mean (fun u => ∑ j ∈ Finset.Ico 1 i, dot (dt (a.U j) (t,u)) (x a (i-j) (t,u))) := by
  let S := Finset.Ico 1 i
  let A := fun j (u : ℝ) => dot (a.m j t) (x a (i-j) (t,u))
  let B := fun j (u : ℝ) => dot (dt (a.U j) (t,u)) (x a (i-j) (t,u))
  have hx (j : ℕ) : Continuous (fun u => x a (i-j) (t,u)) :=
    ((ha.osc _).partial 1).smooth.continuous.comp (continuous_const.prodMk continuous_id)
  have hA (j : ℕ) : Continuous (A j) := (dotRight _).continuous.comp (hx j)
  have hB (j : ℕ) : Continuous (B j) := by
    have hu : Continuous (fun u => dt (a.U j) (t,u)) :=
      ((ha.osc j).partial 0).smooth.continuous.comp (continuous_const.prodMk continuous_id)
    exact continuous_finset_sum _ fun k _ =>
      ((continuous_apply k).comp hu).mul ((continuous_apply k).comp (hx j))
  have he (j : ℕ) : mean (A j) = 0 := by
    change mean (fun u => dotRight (a.m j t) (x a (i-j) (t,u))) = 0
    rw [mean_linear _ (hx j),show mean (fun u => x a (i-j) (t,u)) = 0 from mean_angle_derivative (ha.osc _) t,map_zero]
  have h (u : ℝ) : txSum a i (t,u) = ∑ j ∈ S, (A j u + B j u) := by
    apply Finset.sum_congr rfl
    intro j _
    simp [A,B,y,dot,add_mul,Finset.sum_add_distrib]
  rw [funext h,mean_finite_sum S (fun j u => A j u + B j u) (fun j _ => (hA j).add (hB j)),
    mean_finite_sum S B (fun j _ => hB j)]
  exact Finset.sum_congr rfl fun j _ => by rw [mean_add (hA j) (hB j),he,zero_add]

private theorem mean_tx_source {a : Coefficients} (ha : RegularCoefficients a)
    (X : Plane → V 4) (hX : ContDiff ℝ ∞ X) (i : ℕ) (t : ℝ) :
    mean (fun u => dot (X (t,u)) (dt (a.U i) (t,u)) + txSum a i (t,u)) =
      mean (fun u => dot (X (t,u)) (dt (a.U i) (t,u)) +
        ∑ j ∈ Finset.Ico 1 i, dot (dt (a.U j) (t,u)) (x a (i-j) (t,u))) := by
  let U := fun j (u : ℝ) => dt (a.U j) (t,u)
  let Y := fun j (u : ℝ) => y a j (t,u)
  let fast := fun j (u : ℝ) => x a j (t,u)
  have hU (j : ℕ) : Continuous (U j) := ((ha.osc j).partial 0).smooth.continuous.comp (continuous_const.prodMk continuous_id)
  have hY (j : ℕ) : Continuous (Y j) := (continuous_const (y := a.m j t)).add (hU j)
  have hV (j : ℕ) : Continuous (fast j) := ((ha.osc _).partial 1).smooth.continuous.comp (continuous_const.prodMk continuous_id)
  have hdot {f w : ℝ → V 4} (hf : Continuous f) (hw : Continuous w) :
      Continuous (fun u => dot (f u) (w u)) :=
    continuous_finset_sum _ (fun k _ => ((continuous_apply k).comp hf).mul ((continuous_apply k).comp hw))
  have hXU := hdot (hX.continuous.comp ((continuous_const (y := t)).prodMk (continuous_id (X := ℝ)))) (hU i)
  have hy : Continuous (fun u => txSum a i (t,u)) :=
    continuous_finset_sum (Finset.Ico 1 i) (fun j _ => hdot (hY j) (hV (i-j)))
  have hr := continuous_finset_sum (Finset.Ico 1 i) (fun j _ => hdot (hU j) (hV (i-j)))
  exact (mean_add hXU hy).trans ((congrArg (_ + ·) (reduced_tx_mean ha i t)).trans (mean_add hXU hr).symm)

theorem nextSlow_growth {a : Cell → Coefficients} {M U : ℕ} (g : Geometry) (B : LeadingGrowth g)
    (ha : ∀ cell, RegularCoefficients (a cell)) (H : RecursiveGrowth a M U)
    (i : ℕ) (hi : 1 ≤ i) (hm : i ≤ M+1) (hu : i ≤ U) :
    ProfileGrowth (3*(i:ℤ)-1) (fun cell (p : Plane) => nextSlow (inCell g cell) (a cell) i p.1) := by
  let G := inCell g
  let X := fun cell (p : Plane) => fullX (G cell) p.1 p.2
  let Z := fun cell (p : Plane) => dot (X cell p) (dt ((a cell).U i) p)
  let R := fun cell (p : Plane) => ∑ j ∈ Finset.Ico 1 i, dot (dt ((a cell).U j) p) (x (a cell) (i-j) p)
  have hZ : ProfileGrowth (3*(i:ℤ)-1) Z := (B.full.dot ((H.osc i hi hu).derivAxis 0)).mono (by omega)
  have hR : ProfileGrowth (3*(i:ℤ)-1) R := H.reducedTx i hu
  have hA : ProfileGrowth (3*(i:ℤ)-1) (fun cell (p : Plane) => -(mean fun u => ttSum (a cell) i (p.1,u))/2) := by
    have hh := (((H.tt i hm (by omega)).mean).mono (show 3*(i:ℤ)-2 ≤ 3*(i:ℤ)-1 by omega)).const_smul (-(2:ℝ)⁻¹)
    convert hh using 1
    funext cell p
    change -(mean _)/2 = -(2:ℝ)⁻¹ * mean _
    ring
  have hB := ((hZ.add hR).mean).neg
  have hd := ProfileGrowth.dual (u := fun _ (p : Plane) => seedY g.seed g.c p.1) (v := fun _ _ => g.c • e₁)
    B.slowDual hA hB
  convert hd using 1
  funext cell p
  change dualCombination _ _ _ (-mean _) = dualCombination _ _ _ (-mean _)
  rw [mean_tx_source (ha cell) (X cell) (B.full.smooth cell) i p.1]
  rfl

end HyperbolicPlane.Profiles.Planar
