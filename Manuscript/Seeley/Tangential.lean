import Manuscript.Seeley.Extension

/-! Tangential differentiation of the particular Seeley extension in §8.
At each fixed negative normal coordinate the reflected series has a
finite cutoff independent of the angular coordinate. -/

noncomputable section
open Set
open scoped ContDiff
namespace Manuscript.Seeley

private def Slices (l r : ℝ) (f g : Field) : Prop :=
  ∀ t ∈ Icc l r, ∀ θ, HasDerivAt (fun x => f (t,x)) (g (t,θ)) θ

variable {l r d : ℝ} {f g : Field}

private theorem trim_slices (hd : 0 < d) (hf : Slices 0 d f g)
    {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    HasDerivAt (fun x => trim d f (t,x)) (trim d g (t,θ)) θ := by
  by_cases h : t ≤ d
  · exact (hf t ⟨ht,h⟩ θ).const_mul (mask d (t,θ))
  · have hz (v : Field) (x : ℝ) : trim d v (t,x) = 0 :=
      trim_zero hd v _ (by dsimp; linarith)
    simp only [hz]
    exact hasDerivAt_const θ 0

private theorem reflected_slices (hd : 0 < d) (hf : Slices 0 d f g) (t θ : ℝ) :
    HasDerivAt (fun x => reflectExtend (trim d f) (t,x))
      (reflectExtend (trim d g) (t,θ)) θ := by
  by_cases ht : 0 ≤ t
  · simpa only [reflectExtend, if_pos ht] using trim_slices hd hf ht θ
  have ht' : 0 < -t := neg_pos.mpr (lt_of_not_ge ht)
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (3*d/4/(-t)) (by norm_num : (1:ℝ) < 2)
  have he (v : Field) (x : ℝ) : reflectExtend (trim d v) (t,x) =
      ∑ k ∈ Finset.range N, term (trim d v) k (t,x) := by
    rw [reflectExtend, if_neg ht]
    apply tsum_eq_sum
    intro k hk
    have hn : N ≤ k := Nat.le_of_not_gt (fun h => hk (Finset.mem_range.mpr h))
    have hk' := (div_lt_iff₀ ht').mp
      (hN.trans_le (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn))
    have hz : 3*d/4 ≤ (dilation k (t,x)).1 := by
      rw [dilation_apply]
      dsimp
      linarith
    change a k * trim d v (dilation k (t,x)) = 0
    rw [trim_zero hd v _ hz,mul_zero]
  simp only [he]
  apply HasDerivAt.fun_sum
  intro k _
  have hk : 0 ≤ -(2:ℝ)^k * t :=
    mul_nonneg_of_nonpos_of_nonpos (by exact neg_nonpos.mpr (by positivity)) (le_of_not_ge ht)
  exact (trim_slices hd hf hk θ).const_mul (a k)

private theorem left_slices (hd : 0 < d) (hf : Slices 0 d f g) (t θ : ℝ) :
    HasDerivAt (fun x => leftExtension hd f (t,x)) (leftExtension hd g (t,θ)) θ :=
  reflected_slices hd hf (toIcoMod (show 0 < 2*d by positivity) (-d) t) θ

private theorem extend_slices (h : l < r) (hf : Slices l r f g) (t θ : ℝ) :
    HasDerivAt (fun x => extend h f (t,x)) (extend h g (t,θ)) θ := by
  have hm : Slices 0 (r-l) (move l f) (move l g) := by
    intro u hu v
    simp only [move_eq]
    exact hf _ ⟨by linarith [hu.1],by linarith [hu.2]⟩ v
  have hr : Slices 0 (r-l) (rev (r-l) (move l f)) (rev (r-l) (move l g)) := by
    intro u hu v
    exact hm (r-l-u) ⟨by linarith [hu.2],by linarith [hu.1]⟩ v
  simp only [extend,move_eq]
  exact (left_slices (sub_pos.mpr h) hm (t + -l) θ).add
    (left_slices (sub_pos.mpr h) hr (r-l-(t + -l)) θ)

/-- The same bounded extension commutes with every tangential derivative,
including on both seams of the double. -/
theorem extension_tangential (l r : ℝ) (h : l < r) :
    ∃ E, Extends l r E ∧ ∀ f, Smooth l r f → ∀ k : ℕ, ∀ t θ : ℝ,
      iteratedDeriv k (fun x => E f (t,x)) θ =
        E (fun p => iteratedDeriv k (fun x => f (p.1,x)) p.2) (t,θ) := by
  refine ⟨extend h, extend_spec h, ?_⟩
  intro f hf k
  induction k with
  | zero => simp
  | succ k ih =>
    intro t θ
    have hd : Slices l r (fun p => iteratedDeriv k (fun x => f (p.1,x)) p.2)
        (fun p => iteratedDeriv (k+1) (fun x => f (p.1,x)) p.2) := by
      intro u hu v
      have hs : ContDiff ℝ ∞ (fun x => f (u,x)) :=
        hf.1.comp_contDiff (g := f) (f := fun x : ℝ => (u,x))
          (contDiff_const.prodMk contDiff_id) (fun _ => mem_band.mpr hu)
      change HasDerivAt (iteratedDeriv k (fun x => f (u,x)))
        (iteratedDeriv (k+1) (fun x => f (u,x)) v) v
      rw [iteratedDeriv_succ]
      exact (ContDiff.differentiable_iteratedDeriv' k (contDiff_infty.mp hs (k+1)) v).hasDerivAt
    rw [iteratedDeriv_succ,funext (ih t)]
    exact (extend_slices h hd t θ).deriv

end Manuscript.Seeley
