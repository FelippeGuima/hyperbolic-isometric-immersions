import HyperbolicPlane.UniformProfileJets
import HyperbolicPlane.FrameConvergence
/-! The order-three asymptotic frame, and all of its fixed higher derivatives,
obtained from the actual error estimates in the fast charts. -/
noncomputable section
open Filter Real
open scoped ContDiff Topology
namespace HyperbolicPlane.Profiles
open private ordered_mixed from HyperbolicPlane.ProfileGrowth
open private tangent_smooth from HyperbolicPlane.FrameConvergence

private theorem limit_of_remainder {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → Cell → Plane → E} {b : Cell → Plane → E}
    (hf : ∀ n c, ContDiff ℝ ∞ (f n c)) (hb : ProfileGrowth 0 b)
    (H : ∀ j h : ℕ, ∃ C > (0:ℝ), ∀ N ≥ 1, ∀ c (p : Plane), belongs c p.1 →
      ‖mixedD j h (f N c-b c) p‖ ≤ C/N) : ProfileJetLimit f b := by
  refine ⟨hf,BoundedJetsOn.of_profile hb (fun _ _ hp => hp),fun w ε hε => ?_⟩
  let j := w.count 0
  let h := w.count 1
  have hc (v : Plane → E) (hv : ContDiff ℝ ∞ v) : orderedJet w v = mixedD j h v := by
    simpa only [zero_add,mixedD,Function.iterate_zero_apply] using ordered_mixed w 0 0 hv
  obtain ⟨C,hC,Hc⟩ := H j h
  obtain ⟨m,hm⟩ := exists_nat_gt (C/ε)
  filter_upwards [eventually_ge_atTop (max 1 m)] with N hN
  intro c p hp
  have hN' := (le_max_left 1 m).trans hN
  have hn : 0 < (N:ℝ) := by exact_mod_cast (zero_lt_one.trans_le hN')
  have hm' : (m:ℝ) ≤ N := by exact_mod_cast (le_max_right 1 m).trans hN
  have hr := mixedD_add (f := f N c - b c) (g := b c) ((hf N c).sub (hb.smooth c)) (hb.smooth c) j h
  rw [sub_add_cancel] at hr
  rw [hc _ (hf N c),hc _ (hb.smooth c),dist_eq_norm,congrFun hr p,Pi.add_apply,add_sub_cancel_right]
  exact (Hc N hN' c p hp).trans_lt ((div_lt_iff₀ hn).mpr
    (((div_lt_iff₀' hε).mp hm).trans_le (mul_le_mul_of_nonneg_left hm' hε.le)))

theorem tangent_jet_limits (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (L : ℕ) (hL : 1 ≤ L) :
    let F := (constructed g.seed g.speed g.c g.E).F L
    ProfileJetLimit (fun n => timeTangent (F n) n) (fun _ (p : Plane) => seedY g.seed g.c p.1) ∧
      ProfileJetLimit (fun n => normalizedTangent (F n) n) (modelTangent g) := by
  let F := (constructed g.seed g.speed g.c g.E).F L
  have hs (n c) := tangent_smooth (constructed_expansion _ _ _ _ hg L n).smooth n c
  constructor
  · apply limit_of_remainder (fun n c => (hs n c).1) (seed_time_profile g.seed g.c 0)
    intro j h
    obtain ⟨C,hC,H⟩ := fast_tangent_uniform g hg L hL j h
    exact ⟨C,hC,fun n hn c p hp => (H n hn c p hp).1⟩
  · apply limit_of_remainder (fun n c => (hs n c).2) (modelTangent_growth g hg)
    intro j h
    obtain ⟨C,hC,H⟩ := fast_tangent_uniform g hg L hL j h
    exact ⟨C,hC,fun n hn c p hp => (H n hn c p hp).2⟩

theorem fast_scale_limit : ProfileJetLimit (fun n c (_ : Plane) => cosh (cellMidpoint c)/frequency n c)
    (fun _ _ => (0:ℝ)) := by
  apply limit_of_remainder (fun _ _ => contDiff_const) (ProfileGrowth.const 0)
  intro j h
  refine ⟨4,by norm_num,fun N hN cell p _ => ?_⟩
  let a := cosh (cellMidpoint cell)/frequency N cell
  have hm := (cell_frequency_bounds cell _ (belongs_cellMidpoint cell)).1
  have hl : cosh (cellMidpoint cell) ≤ 4*(multiplier cell) := by
    exact (show cosh (cellMidpoint cell) ≤ cosh (cellMidpoint cell)^8 by
      simpa using pow_le_pow_right₀ (one_le_cosh _) (by decide : 1 ≤ 8)).trans hm
  have hn : 0 < (N:ℝ) := by exact_mod_cast (zero_lt_one.trans_le hN)
  have hbound : |a| ≤ 4/N := by
    rw [abs_of_pos (div_pos (cosh_pos _) (frequency_pos hN _)),div_le_div_iff₀ (frequency_pos hN _) hn]
    simpa only [frequency,mul_assoc,mul_left_comm,mul_comm] using mul_le_mul_of_nonneg_right hl hn.le
  change ‖mixedD j h ((fun _ : Plane => a) - fun _ => 0) p‖ ≤ _
  rw [show ((fun _ : Plane => a) - fun _ => 0) = fun _ => a from by ext; simp]
  rw [mixedD_timeLift (f := fun _ => a) contDiff_const j h]
  have hz (j : ℕ) : iteratedDeriv (j+1) (fun _ : ℝ => a) = 0 := by
    induction j with
    | zero => rw [iteratedDeriv_one]; funext x; simp
    | succ j ih => rw [iteratedDeriv_succ,ih]; funext x; simp
  cases h <;> cases j <;> simp_all <;> positivity

end HyperbolicPlane.Profiles
