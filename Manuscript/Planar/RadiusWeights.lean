import Manuscript.Planar.Frame
import HyperbolicPlane.RadiusGrowth

/-! Width and radius estimates for every fixed c in (0,1). -/
noncomputable section
open scoped ContDiff
namespace HyperbolicPlane.Profiles.Planar

private theorem switch_affine (s : Seed) (c : Cell) : ∃ k b : ℝ, |k| ≤ width⁻¹ ∧
    switching s c = (fun t => s.χ (k*t+b)) ∧
    ∀ t, belongs c t → k*t+b ∈ Set.Icc 0 1 := by
  have hw := width_pos
  have hargs (t : ℝ) (n : ℕ) (hl : ((n:ℝ)+1)*width ≤ t) (hr : t ≤ ((n:ℝ)+2)*width) :
      width⁻¹*t+(-(n:ℝ)-1) ∈ Set.Icc 0 1 := by
    rw [← div_eq_inv_mul]
    constructor <;> linarith [(le_div_iff₀ hw).mpr hl,(div_le_iff₀ hw).mpr hr]
  cases c with
  | center =>
    have hz := s.χ_left 0 (by constructor <;> norm_num)
    refine ⟨0,0,by simp [hw.le],by funext t; simp [switching,hz],fun _ _ => by simp⟩
  | positive n =>
    refine ⟨width⁻¹,-(n:ℝ)-1,by simp [abs_of_pos hw],?_,fun t ht => hargs t n ht.1 ht.2⟩
    funext t; simp only [switching]; congr 1; rw [div_eq_inv_mul]; ring
  | negative n =>
    refine ⟨-width⁻¹,-(n:ℝ)-1,by simp [abs_of_pos hw],?_,fun t ht => ?_⟩
    · funext t; simp only [switching]; congr 1; rw [div_eq_inv_mul]; ring
    · simpa only [mul_neg,neg_mul] using hargs (-t) n ht.1 ht.2

theorem switching_growth (s : Seed) : ProfileGrowth 0 (fun c (p : Plane) => switching s c p.1) := by
  apply ProfileGrowth.timeLift
  · intro c
    obtain ⟨k,b,_,he,_⟩ := switch_affine s c
    rw [he]; exact s.χ_smooth.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  · intro j
    obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
      ((s.χ_smooth.continuous_iteratedDeriv j (by exact_mod_cast (show (j:ℕ∞) ≤ ⊤ from le_top))).continuousOn)
    refine ⟨(width⁻¹)^j * max B 1, mul_pos (pow_pos (inv_pos.mpr width_pos) j)
      (zero_lt_one.trans_le (le_max_right ..)),fun c t ht => ?_⟩
    obtain ⟨k,b,hk,he,hm⟩ := switch_affine s c
    have hh := congrFun (iteratedDeriv_comp_const_mul (f := fun u => s.χ (u+b))
      (contDiff_infty.mp (s.χ_smooth.comp (contDiff_id.add contDiff_const)) j) k) t
    rw [iteratedDeriv_comp_add_const] at hh
    rw [he,show iteratedDeriv j (fun t => s.χ (k*t+b)) t = _ from hh]
    simp only [Real.norm_eq_abs,abs_mul,abs_pow,zpow_zero,mul_one]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg k) hk j) ((hB _ (hm t ht)).trans (le_max_left ..))
      (abs_nonneg _) (pow_nonneg (inv_nonneg.mpr width_pos.le) j)


theorem normalized_radius_mem (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (t : ℝ) :
    1 - dot (splitD g t) (splitD g t) * ((Real.cosh t)⁻¹)^2 ∈ Set.Icc (1 - g.c^2) 1 := by
  have hd : dot (splitD g t) (splitD g t) = g.c ^ 2 := by
    simp [splitD_eq hg, dot, e₁, Fin.sum_univ_four, sq]
  rw [hd]
  have hpos := Real.cosh_pos t
  have hi : (Real.cosh t)⁻¹ ≤ 1 := (inv_le_one₀ hpos).mpr (Real.one_le_cosh t)
  have hs : ((Real.cosh t)⁻¹)^2 ≤ 1 := by simpa using pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) hi 2
  exact ⟨sub_le_sub_left (mul_le_of_le_one_right (sq_nonneg _) hs) _,
    sub_le_self _ (by positivity)⟩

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
  have hlow : 0 < 1 - g.c^2 := by nlinarith [hg.2.1,hg.2.2.1]
  have hpos (t : ℝ) : 0 < x t := lt_of_lt_of_le hlow (hmem t).1
  have hr : ProfileGrowth 0 (fun _ (p : Plane) => r p.1) :=
    hx.compact_comp₀ isCompact_Icc (fun _ p _ => hmem p.1)
      (fun t ht => Real.contDiffAt_sqrt (by linarith [ht.1])) (fun _ p => Real.contDiffAt_sqrt (hpos p.1).ne')
  have hrp (t : ℝ) : 0 < r t := Real.sqrt_pos.mpr (hpos t)
  have hri := hr.inv_bounded (fun _ p => (hrp p.1).ne')
    (δ := Real.sqrt (1-g.c^2)) (Real.sqrt_pos.mpr hlow) (fun _ p _ => by
      rw [abs_of_pos (hrp p.1)]
      exact Real.sqrt_le_sqrt (hmem p.1).1)
  have he (t : ℝ) : radius g t = Real.cosh t * r t := by
    have hh := Real.sq_sqrt (hpos t).le
    have hr' : 0 < radius g t := radius_pos hg t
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

end HyperbolicPlane.Profiles.Planar
