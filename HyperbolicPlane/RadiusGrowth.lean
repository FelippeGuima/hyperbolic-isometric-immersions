import HyperbolicPlane.ParameterBounds

/-! Normalization of the radius by cosh in §3.1, including the inverse on all cells. -/
noncomputable section
open scoped ContDiff
namespace HyperbolicPlane.Profiles

theorem ProfileGrowth.rotate {d : ℤ} {v : Cell → Plane → V 2} (hv : ProfileGrowth d v) (speed : ℝ) :
    ProfileGrowth d (fun c p => Profiles.rotate (speed*p.1) (v c p)) := by
  have hr := rotation_growth speed
  have h (i : Fin 2) : ProfileGrowth d (fun c p => Profiles.rotate (speed*p.1) (v c p) i) := by
    fin_cases i
    · simpa only [zero_add] using ((hr.component 0).mul (hv.component 0)).sub ((hr.component 1).mul (hv.component 1))
    · simpa only [zero_add] using ((hr.component 1).mul (hv.component 0)).add ((hr.component 0).mul (hv.component 1))
  exact pi (fun c => contDiff_pi.mpr (fun i => (h i).smooth c)) h

/-- The square of the normalized radius stays in [3/4,1] globally. -/
theorem normalized_radius_mem (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (t : ℝ) :
    1 - dot (splitD g t) (splitD g t) * ((Real.cosh t)⁻¹)^2 ∈ Set.Icc (3/4:ℝ) 1 := by
  let D := dot (splitD g t) (splitD g t)
  have hn (v : V 4) : 0 ≤ dot v v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hd : D ≤ (1/2:ℝ)^2 := by
    have h := projected_split_pythagoras (g := g) hg.2.2.2.1 t
    have hc := sq_le_sq' (show -(1/2:ℝ) ≤ g.c by linarith [hg.2.1]) hg.2.2.1.le
    linarith [hn (projectedV g t)]
  have hpos := Real.cosh_pos t
  have hi : (Real.cosh t)⁻¹ ≤ 1 := (inv_le_one₀ hpos).mpr (Real.one_le_cosh t)
  have hs : ((Real.cosh t)⁻¹)^2 ≤ 1 := by simpa using pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) hi 2
  have hh := mul_le_mul_of_nonneg_left hs (hn (splitD g t))
  constructor
  · dsimp [D] at hd; linarith
  · exact sub_le_self _ (mul_nonneg (hn _) (sq_nonneg _))

theorem radius_weights (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (hf : ∀ i, ProfileGrowth 0 (fun _ (p : Plane) => g.E p.1 i)) :
    ProfileGrowth 1 (fun _ (p : Plane) => radius g p.1) ∧
    ProfileGrowth (-1) (fun _ (p : Plane) => (radius g p.1)⁻¹) := by
  let x := fun t => 1-dot (splitD g t) (splitD g t)*((Real.cosh t)⁻¹)^2
  let r := fun t => Real.sqrt (x t)
  have hp := (ProfileGrowth.coord hf (ProfileGrowth.const (g.c • e₁))).lift hf
  have hD : ProfileGrowth 0 (fun _ (p : Plane) => splitD g p.1) := (ProfileGrowth.const _).sub hp
  have hx : ProfileGrowth 0 (fun _ (p : Plane) => x p.1) := by
    have hS : ProfileGrowth 0 (fun _ (p : Plane) => (Real.cosh p.1)⁻¹) := sech_growth.mono (by decide)
    simpa only [x,pow_two] using (ProfileGrowth.const (1:ℝ)).sub ((hD.dot hD).mul (hS.mul hS))
  have hmem := normalized_radius_mem g hg
  have hpos (t : ℝ) : 0 < x t := lt_of_lt_of_le (by norm_num : (0:ℝ)<3/4) (hmem t).1
  have hr : ProfileGrowth 0 (fun _ (p : Plane) => r p.1) :=
    hx.compact_comp₀ isCompact_Icc (fun _ p _ => hmem p.1)
      (fun t ht => Real.contDiffAt_sqrt (by linarith [ht.1])) (fun _ p => Real.contDiffAt_sqrt (hpos p.1).ne')
  have hrp (t : ℝ) : 0 < r t := Real.sqrt_pos.mpr (hpos t)
  have hri := hr.inv_bounded (fun _ p => (hrp p.1).ne') (δ := (1/2:ℝ)) (by norm_num) (fun _ p _ => by
    rw [abs_of_pos (hrp p.1)]
    nlinarith [Real.sq_sqrt (hpos p.1).le,(hmem p.1).1,hrp p.1])
  have he (t : ℝ) : radius g t = Real.cosh t * r t := by
    have hh := Real.sq_sqrt (hpos t).le
    have hr' : 0 < radius g t := (hg.2.2.2.2 t).1
    have he := Real.sq_sqrt (Real.sqrt_pos.mp hr').le
    change radius g t ^ 2 = Real.cosh t ^ 2 - dot (splitD g t) (splitD g t) at he
    change r t ^ 2 = x t at hh
    dsimp [x] at hh
    field_simp [(Real.cosh_pos t).ne'] at hh
    apply (sq_eq_sq₀ hr'.le (mul_pos (Real.cosh_pos t) (hrp t)).le).mp
    rw [he,mul_pow,← hh,mul_comm]
  constructor
  · simpa only [he,add_zero] using cosh_growth.mul hr
  · simpa only [he,mul_inv_rev,add_zero,mul_comm] using sech_growth.mul hri

end HyperbolicPlane.Profiles
