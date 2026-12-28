import HyperbolicPlane.LinearGrowth

/-! Removal of the angularly constant slow terms in (3.11) for the growth induction. -/
noncomputable section
open scoped ContDiff Interval
namespace HyperbolicPlane.Profiles
open CollarRecursion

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

end HyperbolicPlane.Profiles
