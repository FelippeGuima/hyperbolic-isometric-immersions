import HyperbolicPlane.TubeInjective

/-! The inverse of the variable-width tube and its quantitative image balls in §4. -/
noncomputable section
open Set Metric Filter
open scoped Topology ContDiff
namespace HyperbolicPlane.Profiles

def tubeInverse (g : Geometry) (L N : ℕ) (δ : ℝ) : V 4 → V 4 :=
  Function.invFunOn (tubeChart g L N) (tubeDomain δ)

theorem RegularTube.left_inverse {g : Geometry} {L N : ℕ} {δ B C : ℝ} (R : RegularTube g L N δ B C)
    {p : V 4} (hp : p ∈ tubeDomain δ) : tubeInverse g L N δ (tubeChart g L N p) = p :=
  R.injective.leftInvOn_invFunOn hp

theorem RegularTube.inverse_derivative {g : Geometry} {L N : ℕ} {δ B C : ℝ}
    (R : RegularTube g L N δ B C) (hg : Admissible g.seed g.speed g.c g.E) (hB : 0 < B)
    {p : V 4} (hp : p ∈ tubeDomain δ) :
    ∃ T : V 4 ≃L[ℝ] V 4, (T : V 4 →L[ℝ] V 4) = fderiv ℝ (tubeChart g L N) p ∧
      ‖(T.symm : V 4 →L[ℝ] V 4)‖ ≤ B*(1+(p 0)^2) ∧
      HasFDerivAt (tubeInverse g L N δ) (T.symm : V 4 →L[ℝ] V 4) (tubeChart g L N p) := by
  obtain ⟨T,hT,hb⟩ := equivalence_of_tube_lower _ (by positivity) (R.lower p hp)
  have hs := (tubeChart_smooth g hg L N).contDiffAt (x := p)
  have hd : HasFDerivAt (tubeChart g L N) (T : V 4 →L[ℝ] V 4) p := by
    rw [hT]; exact (hs.differentiableAt (by simp)).hasFDerivAt
  have hi := hs.hasStrictFDerivAt' hd (by simp)
  exact ⟨T,hT,hb,(hi.to_local_left_inverse (Filter.mem_of_superset ((isOpen_tubeDomain δ).mem_nhds hp)
    (fun x hx => R.left_inverse hx))).hasFDerivAt⟩

private theorem parameterBall_tube {δ a : ℝ} (hδ : δ ≤ 1) (ha : 0 < a) (hd : a ≤ δ/16)
    {p : V 4} (hp : p ∈ tubeDomain (δ/4)) :
    closedBall p (a/(1+(p 0)^2)) ⊆ tubeDomain δ := by
  let m := 1+(p 0)^2
  have hm : 1 ≤ m := by dsimp [m]; nlinarith [sq_nonneg (p 0)]
  have hmp := zero_lt_one.trans_le hm
  intro q hq
  have hq' : ‖q-p‖ ≤ a/m := by simpa only [dist_eq_norm] using mem_closedBall.mp hq
  have hcoord (i : Fin 4) : |q i-p i| ≤ a/m := (norm_le_pi_norm (q-p) i).trans hq'
  have hnear : |q 0-p 0| ≤ 1 := (hcoord 0).trans ((div_le_self ha.le hm).trans (by linarith))
  have htime := tube_width_comparable hnear
  change 1+(q 0)^2 ≤ 3*m at htime
  have h (i : Fin 4) (hi : |p i| < (δ/4)/m) : |q i| < δ/(1+(q 0)^2) := by
    have ht : |q i| < (a+δ/4)/m := by
      rw [add_div]
      have htri := abs_add_le (q i-p i) (p i)
      rw [sub_add_cancel] at htri
      exact htri.trans_lt (add_lt_add_of_le_of_lt (hcoord i) hi)
    have hs : (a+δ/4)*3 ≤ δ := by linarith
    have hqpos : 0 < 1+(q 0)^2 := by positivity
    apply ht.trans_le ((div_le_div_iff₀ hmp hqpos).mpr ?_)
    have hp' : 0 ≤ a+δ/4 := by linarith
    linarith only [mul_le_mul_of_nonneg_left htime hp',mul_le_mul_of_nonneg_right hs hmp.le]
  exact ⟨h 2 hp.1,h 3 hp.2⟩

/-- Parameters of every point in the ambient ball stay in the small parameter ball:
the contraction image estimate gives a preimage there, and injectivity identifies it. -/
theorem RegularTube.image_ball {g : Geometry} {L N : ℕ} {δ B C : ℝ} (R : RegularTube g L N δ B C)
    (hg : Admissible g.seed g.speed g.c g.E) (hδ : δ ≤ 1) (hB : 0 < B) (hC : 0 < C)
    {a : ℝ} (ha : 0 < a) (haδ : a ≤ δ/16) (haC : 2*B*C*a ≤ 1)
    {p : V 4} (hp : p ∈ tubeDomain (δ/4)) {y : V 4}
    (hy : y ∈ closedBall (tubeChart g L N p) (a/(2*B)/(1+(p 0)^2)^2)) :
    tubeInverse g L N δ y ∈ closedBall p (a/(1+(p 0)^2)) ∧
      tubeInverse g L N δ y ∈ tubeDomain δ ∧ tubeChart g L N (tubeInverse g L N δ y) = y := by
  let m := 1+(p 0)^2
  let r := a/m
  have hm : 1 ≤ m := by dsimp [m]; nlinarith [sq_nonneg (p 0)]
  have hmp := zero_lt_one.trans_le hm
  have hr : 0 ≤ r := div_nonneg ha.le hmp.le
  have hsub := parameterBall_tube hδ ha haδ hp
  have hp' := hsub (mem_closedBall_self hr)
  obtain ⟨T,hT,hbound,_⟩ := R.inverse_derivative hg hB hp'
  let e : NNReal := ⟨C*r,mul_nonneg hC.le hr⟩
  have hs : δ/4/m ≤ 1 := (div_le_self (by linarith : 0 ≤ δ/4) hm).trans (by linarith)
  have hvar (x : V 4) (hx : x ∈ closedBall p r) :
      ‖fderiv ℝ (tubeChart g L N) x - (T : V 4 →L[ℝ] V 4)‖ ≤ e := by
    rw [hT,norm_sub_rev]
    have he : ‖p-x‖ ≤ r := by simpa only [dist_eq_norm,norm_sub_rev x p] using mem_closedBall.mp hx
    exact (R.variation p x (hp.1.le.trans hs) (hp.2.le.trans hs)).trans (mul_le_mul_of_nonneg_left he hC.le)
  have hin := tube_closedBall_image p hr T (fun x _ => (tubeChart_smooth g hg L N).differentiable (by simp) x) hvar
  have hinv : (B*m)⁻¹ ≤ ‖(T.symm : V 4 →L[ℝ] V 4)‖⁻¹ := inv_anti₀ T.norm_symm_pos hbound
  have he : a/(2*B)/m^2 ≤ ((B*m)⁻¹-C*r)*r := by
    dsimp [r]
    field_simp [hB.ne',hmp.ne']
    nlinarith [mul_le_mul_of_nonneg_right haC ha.le]
  have hw := he.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right hinv (C*r)) hr)
  obtain ⟨x,hx,hxy⟩ := hin (closedBall_subset_closedBall hw hy)
  rw [← hxy,R.left_inverse (hsub hx)]
  exact ⟨hx,hsub hx,rfl⟩

end HyperbolicPlane.Profiles
