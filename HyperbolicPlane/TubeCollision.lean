import HyperbolicPlane.TubeChartBounds

/-! The two real coordinate estimates controlling a possible collision in §4. -/
noncomputable section
namespace HyperbolicPlane.Profiles

/-- If two real times are within one, their tube widths differ by a factor of at most three. -/
theorem tube_width_comparable {t u : ℝ} (h : |t-u| ≤ 1) : 1+t^2 ≤ 3*(1+u^2) := by
  have hh := pow_le_pow_left₀ (abs_nonneg (t-u)) h 2
  rw [sq_abs] at hh
  nlinarith [sq_nonneg (t-2*u)]

/-- Displacements in the two normal coordinates of a point in the tube have small
ambient components because its frame is orthonormal. -/
private theorem tube_normal_component (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    {δ : ℝ} {p : V 4} (hp : p ∈ tubeDomain δ) (k : Fin 4) :
    |liftVec g.E (p 0) ![p 2,p 3] k| ≤ 2*δ/(1+(p 0)^2) := by
  have hE (i : Fin 2) : |g.E (p 0) i k| ≤ 1 := by
    have hh := Finset.single_le_sum (f := fun j => (g.E (p 0) i j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ k)
    have he := (hg.2.2.2.1.2 (p 0) i i).1
    simp only [ite_true,dot,← sq] at he
    rw [he] at hh
    exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by simpa using hh)
  change |p 2*g.E (p 0) 0 k+p 3*g.E (p 0) 1 k| ≤ _
  have he (j : Fin 4) (i : Fin 2) : |p j*g.E (p 0) i k| ≤ |p j| := by
    rw [abs_mul]; simpa using mul_le_mul_of_nonneg_left (hE i) (abs_nonneg (p j))
  rw [mul_div_assoc]
  linarith [abs_add_le (p 2*g.E (p 0) 0 k) (p 3*g.E (p 0) 1 k),he 2 0,he 3 1,hp.1,hp.2]

/-- A possible collision is local on the μ(t) scale. The lower bound in the second
coordinate and the upper bound in the first hold for the large-frequency slow curve. -/
theorem tube_collision_local (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (L N : ℕ) {A b : ℝ} (hA : 0 ≤ A) (hb : 0 < b)
    (ht : ∀ t u, b*|t-u| ≤ |slowCurve g.seed g.speed g.c g.E L N t 1 - slowCurve g.seed g.speed g.c g.E L N u 1|)
    (hx : ∀ t u, |slowCurve g.seed g.speed g.c g.E L N t 0 - slowCurve g.seed g.speed g.c g.E L N u 0| ≤ A*|t-u|)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδb : 4*δ ≤ b) {p q : V 4} (hp : p ∈ tubeDomain δ) (hq : q ∈ tubeDomain δ)
    (he : tubeChart g L N p = tubeChart g L N q) :
    ‖p-q‖ ≤ max (8/b) (max ((8+8*A/b)/g.c) 4) * (δ/(1+(p 0)^2)) := by
  let Γ := slowCurve g.seed g.speed g.c g.E L N
  let W := fun v : V 4 => liftVec g.E (v 0) ![v 2,v 3]
  let m := 1+(p 0)^2
  let m' := 1+(q 0)^2
  have hm : 0 < m := by dsimp [m]; positivity
  have hm' : 0 < m' := by dsimp [m']; positivity
  let D := δ/m
  let D' := δ/m'
  have hd : 0 ≤ D := div_nonneg hδ hm.le
  have hW (k : Fin 4) : |W p k-W q k| ≤ 2*D + 2*D' := by
    have h₁ := tube_normal_component g hg hp k
    have h₂ := tube_normal_component g hg hq k
    change |W p k| ≤ _ at h₁
    change |W q k| ≤ _ at h₂
    rw [mul_div_assoc] at h₁ h₂
    exact (abs_sub ..).trans (add_le_add h₁ h₂)
  have ht' : Γ (p 0) 1 - Γ (q 0) 1 = -(W p 1-W q 1) := by
    have e := congrFun he 1
    change Γ (p 0) 1 + p 1*(g.c*0) + W p 1 = Γ (q 0) 1 + q 1*(g.c*0) + W q 1 at e
    linarith
  have hx' : g.c*(p 1-q 1) = -(Γ (p 0) 0 - Γ (q 0) 0)-(W p 0-W q 0) := by
    have e := congrFun he 0
    change Γ (p 0) 0 + p 1*(g.c*1) + W p 0 = Γ (q 0) 0 + q 1*(g.c*1) + W q 0 at e
    linarith
  have hb₁ := ht (p 0) (q 0)
  change _ ≤ |Γ (p 0) 1-Γ (q 0) 1| at hb₁
  rw [ht',abs_neg] at hb₁
  have htime : |p 0-q 0| ≤ 1 := by
    have h₁ : D ≤ δ := div_le_self hδ (by dsimp [m]; nlinarith [sq_nonneg (p 0)])
    have h₂ : D' ≤ δ := div_le_self hδ (by dsimp [m']; nlinarith [sq_nonneg (q 0)])
    apply (le_of_mul_le_mul_left (a := b) (by linarith [hW 1]) hb)
  have hwidth : D' ≤ 3*D := by
    have hh : m ≤ 3*m' := tube_width_comparable htime
    change δ/m' ≤ 3*(δ/m)
    rw [← mul_div_assoc,div_le_div_iff₀ hm' hm]
    linarith only [mul_le_mul_of_nonneg_left hh hδ]
  have hdt : |p 0-q 0| ≤ (8/b)*D := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hb]; linarith [hW 1]
  have hdx : |p 1-q 1| ≤ ((8+8*A/b)/g.c)*D := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hg.2.1]
    have e := congrArg abs hx'
    simp only [abs_mul,abs_of_pos hg.2.1] at e
    have hb' := abs_sub (-(Γ (p 0) 0 - Γ (q 0) 0)) (W p 0-W q 0)
    rw [abs_neg] at hb'
    have hx₀ := hx (p 0) (q 0)
    change |Γ (p 0) 0-Γ (q 0) 0| ≤ _ at hx₀
    rw [show (8+8*A/b)*D = 8*D+A*((8/b)*D) by ring]
    linarith only [e,hb',hx₀,hW 0,hwidth,mul_le_mul_of_nonneg_left hdt hA]
  have hnormal (i : Fin 4) (hpi : |p i| < D) (hqi : |q i| < D') : |p i-q i| ≤ 4*D :=
    by linarith [abs_sub (p i) (q i)]
  let K := max (8/b) (max ((8+8*A/b)/g.c) 4)
  have leK (a : ℝ) (hh : a ≤ K) : a*D ≤ K*D := mul_le_mul_of_nonneg_right hh hd
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg ((by positivity : 0 ≤ 8/b).trans (le_max_left ..)) hd)]
  intro i
  fin_cases i
  · exact hdt.trans (leK _ (le_max_left ..))
  · exact hdx.trans (leK _ ((le_max_left ..).trans (le_max_right ..)))
  · exact (hnormal 2 hp.1 hq.1).trans (leK _ ((le_max_right ..).trans (le_max_right ..)))
  · exact (hnormal 3 hp.2 hq.2).trans (leK _ ((le_max_right ..).trans (le_max_right ..)))

end HyperbolicPlane.Profiles
