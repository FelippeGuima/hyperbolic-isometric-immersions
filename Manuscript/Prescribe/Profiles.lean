import Manuscript.Annulus.Warped
import Manuscript.Prescribe.JetOperations
import Manuscript.Seeley.Extension

/-! Smooth extensions of the two arbitrary profiles. Apply the tame
extension of §8 to f−1, then restore the constant. This preserves both
the prescribed data and the smallness of every finite jet. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
open HyperbolicSpace.Annulus
namespace Manuscript.Prescribe

variable {U τ : ℝ} {N : ℕ} {f : ℝ → ℝ}

def deviation (f : ℝ → ℝ) (p : Plane) := f p.1 - 1

theorem deviation_smooth (hf : ContDiffOn ℝ ∞ f (Icc 0 U)) :
    Seeley.Smooth 0 U (deviation f) :=
  ⟨(hf.sub contDiffOn_const).comp contDiff_fst.contDiffOn (fun _ h => h.1),
    fun _ _ => rfl⟩

theorem deviation_bound (hU : 0 < U) (hf : Annular.nearOne U N τ f)
    {k : ℕ} (hk : k ≤ N) : Seeley.Bounds (Seeley.band 0 U) k (deviation f) τ := by
  let L := ContinuousLinearMap.fst ℝ ℝ ℝ
  have he : L ⁻¹' Icc 0 U = Seeley.band 0 U := by ext; simp [Seeley.band,L]
  have hs : ContDiffOn ℝ ∞ (fun x => f x - 1) (Icc 0 U) := hf.1.sub contDiffOn_const
  intro j hj p hp
  have hd := L.iteratedFDerivWithin_comp_right hs (uniqueDiffOn_Icc hU)
    (by rw [he]; exact Seeley.band_unique hU) (x := p) hp.1
    (i := j) (WithTop.coe_le_coe.mpr le_top)
  rw [he] at hd
  change ‖iteratedFDerivWithin ℝ j ((fun x => f x - 1) ∘ L) _ p‖ ≤ τ
  rw [hd]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ,Fintype.card_fin,
    norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
    (ContinuousLinearMap.norm_fst_le ..))).trans (hf.2 j (hj.trans hk) _ hp.1).le

def extra (hU : 0 < U) (f : ℝ → ℝ) (u : ℝ) := Seeley.extend hU (deviation f) (u,0)
def profile (hU : 0 < U) (f : ℝ → ℝ) (u : ℝ) := extra hU f u + 1

theorem extra_smooth (hU : 0 < U) (hf : ContDiffOn ℝ ∞ f (Icc 0 U)) :
    ContDiff ℝ ∞ (extra hU f) :=
  ((Seeley.extend_spec hU).1 _ (deviation_smooth hf)).2.1.comp
    (contDiff_id.prodMk contDiff_const)

theorem profile_eq (hU : 0 < U) (hf : ContDiffOn ℝ ∞ f (Icc 0 U)) :
    EqOn (profile hU f) f (Icc 0 U) := by
  intro u hu
  rw [profile,extra,((Seeley.extend_spec hU).1 _ (deviation_smooth hf)).1
    (show (u,0) ∈ Seeley.band 0 U from ⟨hu,mem_univ _⟩),deviation]
  exact sub_add_cancel ..

theorem extra_bound (hU : 0 < U) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {τ : ℝ} {f : ℝ → ℝ}, j ≤ N → 0 < τ →
      Annular.nearOne U N τ f → ∀ u, ‖iteratedFDeriv ℝ j (extra hU f) u‖ ≤ C*τ := by
  obtain ⟨C,hc,hb⟩ := (Seeley.extend_spec hU).2.2.2 j
  refine ⟨C,hc,?_⟩
  intro N τ f hj hτ hf u
  let L := ContinuousLinearMap.inl ℝ ℝ ℝ
  have hL : ‖L‖ ≤ 1 := by
    exact L.opNorm_le_bound zero_le_one (fun x => by simp [L])
  have hs := ((Seeley.extend_spec hU).1 _ (deviation_smooth hf.1)).2.1
  have h := hb _ (deviation_smooth hf.1) τ hτ.le (deviation_bound hU hf hj)
    j le_rfl (L u) (mem_univ _)
  rw [iteratedFDerivWithin_univ] at h
  change ‖iteratedFDeriv ℝ j (Seeley.extend hU (deviation f) ∘ L) u‖ ≤ C*τ
  rw [L.iteratedFDeriv_comp_right hs u (WithTop.coe_le_coe.mpr le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ,Fintype.card_fin]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)).trans h

def tolerance (n : ℕ) : ℝ := (1/((n:ℝ)+1))/2

theorem tolerance_pos (n : ℕ) : 0 < tolerance n := by unfold tolerance; positivity

theorem tolerance_le (n : ℕ) : tolerance n ≤ 1/2 := by
  unfold tolerance
  have h : 1/((n:ℝ)+1) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simp)
  linarith

def smallProfiles (U : ℝ) (f : ℕ → ℝ → ℝ) : Prop :=
  ∀ n, Annular.nearOne U (n+1) (tolerance n) (f n)

theorem extra_small (hU : 0 < U) {F : ℕ → ℝ → ℝ} (hf : smallProfiles U F)
    (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ u, ‖iteratedFDeriv ℝ j (extra hU (F n)) u‖ < ε := by
  obtain ⟨C,_,hb⟩ := extra_bound hU j
  have ht : Tendsto (fun n => C * tolerance n) atTop (𝓝 0) := by
    simpa [tolerance] using (tendsto_one_div_add_atTop_nhds_zero_nat.div_const 2).const_mul C
  filter_upwards [ht.eventually (gt_mem_nhds hε),eventually_ge_atTop j] with n hn hj
  exact fun u => lt_of_le_of_lt (hb (Nat.le_succ_of_le hj) (tolerance_pos n) (hf n) u) hn

theorem profile_limit (hU : 0 < U) {F : ℕ → ℝ → ℝ} (hf : smallProfiles U F) :
    JetLimit atTop (fun n => profile hU (F n)) (fun _ => 1) := by
  have h : JetLimit atTop (fun n => extra hU (F n)) (fun _ => 0) := by
    refine ⟨Eventually.of_forall fun n => extra_smooth hU (hf n).1,contDiff_const,?_⟩
    intro j x
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [tendsto_fst.eventually (extra_small hU hf j hε)] with q hq
    rw [iteratedFDeriv_zero_fun,Pi.zero_apply,dist_zero_right]
    exact hq _
  simpa only [profile,zero_add] using h.add (JetLimit.const atTop (1:ℝ))

def goodProfile (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ u, 3/4 < f u ∧ |deriv f u| < 1/4

theorem profile_good (hU : 0 < U) {F : ℕ → ℝ → ℝ} (hf : smallProfiles U F) :
    ∀ᶠ n in atTop, goodProfile (profile hU (F n)) := by
  filter_upwards [extra_small hU hf 0 (by norm_num : (0:ℝ)<1/4),
    extra_small hU hf 1 (by norm_num : (0:ℝ)<1/4)] with n h₀ h₁
  refine ⟨(extra_smooth hU (hf n).1).add contDiff_const,fun u => ?_⟩
  specialize h₀ u
  specialize h₁ u
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h₀
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_one, Real.norm_eq_abs] at h₁
  unfold profile
  rw [deriv_add_const]
  exact ⟨by linarith [(abs_lt.mp h₀).1],h₁⟩

end Manuscript.Prescribe
