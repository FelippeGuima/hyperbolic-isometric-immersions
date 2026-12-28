import HyperbolicPlane.CompactProfiles
import HyperbolicPlane.LeadingWeights

/-! Bounds for normalized slow variables and the cutoff on every closed cell. -/
noncomputable section
open scoped ContDiff
namespace HyperbolicPlane.Profiles

variable {E D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem ProfileGrowth.compact_comp₀ [ProperSpace D] {f : Cell → Plane → D} (hf : ProfileGrowth 0 f)
    {F : D → E} {K : Set D} (hK : IsCompact K) (hmem : ∀ c p, belongs c p.1 → f c p ∈ K)
    (hF : ∀ x ∈ K, ContDiffAt ℝ ∞ F x) (hs : ∀ c p, ContDiffAt ℝ ∞ F (f c p)) :
    ProfileGrowth 0 (fun c p => F (f c p)) := by
  let S := fun c => {p : Plane | belongs c p.1}
  have hb : BoundedJetsOn S f := BoundedJetsOn.of_profile hf (fun _ _ h => h)
  have h := hb.compact_comp hK hmem hF hs
  refine ⟨h.smooth,fun w => ?_⟩
  obtain ⟨B,hb⟩ := h.jets w
  exact ⟨max B 1,zero_lt_one.trans_le (le_max_right ..),fun c p hc => by simpa using (hb c p hc).trans (le_max_left B 1)⟩

theorem angle_bounded_on_period : BoundedJetsOn cellPeriod (fun _ (p : Plane) => p.2) := by
  refine ⟨fun _ => contDiff_snd,fun w => ?_⟩
  cases w with
  | nil =>
    exact ⟨2*Real.pi,fun c p hp => by
      change |p.2| ≤ _; rw [abs_of_nonneg hp.2.1]; exact hp.2.2⟩
  | cons i w =>
    have he : partialD i (Prod.snd : Plane → ℝ) = fun _ => if i=0 then (0:ℝ) else 1 := by
      funext p; fin_cases i <;> simp [partialD,fderiv_snd]
    have h := BoundedJetsOn.of_profile (S := cellPeriod) (ProfileGrowth.const (if i=0 then (0:ℝ) else 1))
      (fun _ _ hp => hp.1)
    simpa only [orderedJet,he] using h.jets w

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
    refine ⟨0,0,by simp [abs_of_pos hw,hw.le],by funext t; simp [switching,hz],fun _ _ => by simp⟩
  | positive n =>
    refine ⟨width⁻¹,-(n:ℝ)-1,by simp [abs_of_pos hw,hw.le],?_,fun t ht => hargs t n ht.1 ht.2⟩
    funext t; simp only [switching]; congr 1; rw [div_eq_inv_mul]; ring
  | negative n =>
    refine ⟨-width⁻¹,-(n:ℝ)-1,by simp [abs_of_pos hw,hw.le],?_,fun t ht => ?_⟩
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

end HyperbolicPlane.Profiles
