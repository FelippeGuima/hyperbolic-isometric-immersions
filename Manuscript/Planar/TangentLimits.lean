import Manuscript.Planar.FastTangents
import Manuscript.Planar.MatrixData

/-! Uniform convergence in all fixed profile jets. We freeze the scale at
the middle of the cell, so it commutes exactly with differentiation. -/
noncomputable section
open Filter Real
open scoped ContDiff Topology
namespace HyperbolicPlane.Profiles.Planar
open private limit_of_remainder from HyperbolicPlane.TangentJetLimits
open private tangent_smooth from HyperbolicPlane.FrameConvergence
open private partial_const_smul from HyperbolicPlane.PhysicalScaling

theorem modelTangent_growth (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) :
    ProfileGrowth 0 (modelTangent g) := by
  have h := leadingGrowth g hg
  exact midpoint_inverse_growth.smul h.full

theorem fast_tangent_uniform (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (L : ℕ) (hL : 1 ≤ L) (j h : ℕ) : ∃ C > (0:ℝ), ∀ N ≥ 1, ∀ cell (p : Plane), belongs cell p.1 →
      let F := (constructed g.seed g.speed g.c g.E).F L N
      ‖mixedD j h (timeTangent F N cell - fun q => seedY g.seed g.c q.1) p‖ ≤ C/N ∧
      ‖mixedD j h (normalizedTangent F N cell - modelTangent g cell) p‖ ≤ C/N := by
  obtain ⟨C,hC,H⟩ := fast_tangent_jet_bound g hg L hL j h
  refine ⟨4*C,by positivity,fun N hN cell p ht => ?_⟩
  let a := cosh p.1
  let k := frequency N cell
  have hn : (0:ℝ) < N := by exact_mod_cast (zero_lt_one.trans_le hN)
  have hk := frequency_pos hN cell
  have hpow (n : ℕ) (hn' : n ≤ 8) : k⁻¹*a^n ≤ 4/N := by
    have he := (pow_le_pow_right₀ (one_le_cosh p.1) hn').trans (cell_frequency_bounds cell p.1 ht).1
    rw [← div_eq_inv_mul,div_le_div_iff₀ hk hn]
    calc
      a^n*(N:ℝ) ≤ (4*multiplier cell)*N := mul_le_mul_of_nonneg_right he hn.le
      _ = 4*k := by dsimp [k,frequency]; ring
  have bound (d : ℕ) (hd : d ≤ 8) : C*k⁻¹*a^d ≤ 4*C/N := by
    calc
      _ = C*(k⁻¹*a^d) := mul_assoc ..
      _ ≤ C*(4/N) := mul_le_mul_of_nonneg_left (hpow d hd) hC.le
      _ = _ := by ring
  obtain ⟨hy,hu⟩ := H N hN cell p ht
  exact ⟨hy.trans (bound 2 (by decide)),hu.trans ((div_le_self (by positivity) (one_le_cosh _)).trans (bound 4 (by decide)))⟩

theorem tangent_jet_limits (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (L : ℕ) (hL : 1 ≤ L) :
    let F := (constructed g.seed g.speed g.c g.E).F L
    ProfileJetLimit (fun n => timeTangent (F n) n) (fun _ (p : Plane) => seedY g.seed g.c p.1) ∧
      ProfileJetLimit (fun n => normalizedTangent (F n) n) (modelTangent g) := by
  let F := (constructed g.seed g.speed g.c g.E).F L
  have hs (n c) := tangent_smooth (constructed_expansion _ _ _ _ hg L n).smooth n c
  constructor
  · apply limit_of_remainder (fun n c => (hs n c).1) (seed_time_profile g.seed hg.2.1 hg.2.2.1 0)
    intro j h
    obtain ⟨C,hC,H⟩ := fast_tangent_uniform g hg L hL j h
    exact ⟨C,hC,fun n hn c p hp => (H n hn c p hp).1⟩
  · apply limit_of_remainder (fun n c => (hs n c).2) (modelTangent_growth g hg)
    intro j h
    obtain ⟨C,hC,H⟩ := fast_tangent_uniform g hg L hL j h
    exact ⟨C,hC,fun n hn c p hp => (H n hn c p hp).2⟩

theorem fast_scale_sq_limit : ProfileJetLimit (fun n c (_ : Plane) => cosh (cellMidpoint c)^2/frequency n c)
    (fun _ _ => (0:ℝ)) := by
  apply limit_of_remainder (fun _ _ => contDiff_const) (ProfileGrowth.const 0)
  intro j h
  refine ⟨4,by norm_num,fun N hN cell p _ => ?_⟩
  let a := cosh (cellMidpoint cell)^2/frequency N cell
  have hm := (cell_frequency_bounds cell _ (belongs_cellMidpoint cell)).1
  have hl : cosh (cellMidpoint cell)^2 ≤ 4*(multiplier cell) := by
    exact (show cosh (cellMidpoint cell)^2 ≤ cosh (cellMidpoint cell)^8 by
      simpa using pow_le_pow_right₀ (one_le_cosh _) (by decide : 2 ≤ 8)).trans hm
  have hn : 0 < (N:ℝ) := by exact_mod_cast (zero_lt_one.trans_le hN)
  have hbound : |a| ≤ 4/N := by
    rw [abs_of_pos (div_pos (sq_pos_of_pos (cosh_pos _)) (frequency_pos hN _)),div_le_div_iff₀ (frequency_pos hN _) hn]
    simpa only [frequency,mul_assoc,mul_left_comm,mul_comm] using mul_le_mul_of_nonneg_right hl hn.le
  change ‖mixedD j h ((fun _ : Plane => a) - fun _ => 0) p‖ ≤ _
  rw [show ((fun _ : Plane => a) - fun _ => 0) = fun _ => a from by ext; simp]
  rw [mixedD_timeLift (f := fun _ => a) contDiff_const j h]
  have hz (j : ℕ) : iteratedDeriv (j+1) (fun _ : ℝ => a) = 0 := by
    induction j with
    | zero => rw [iteratedDeriv_one]; funext x; simp
    | succ j ih => rw [iteratedDeriv_succ,ih]; funext x; simp
  cases h <;> cases j <;> simp_all <;> positivity

theorem midpoint_growth :
    ProfileGrowth 1 (fun cell (_ : Plane) => cosh (cellMidpoint cell)) := by
  refine ⟨fun _ => contDiff_const,fun w => ?_⟩
  cases w with
  | nil =>
    refine ⟨4,by norm_num,fun cell p ht => ?_⟩
    simpa [orderedJet,abs_of_pos (cosh_pos _)] using
      cell_cosh_comparable cell (belongs_cellMidpoint cell) ht
  | cons i w =>
    obtain ⟨C,hC,h⟩ := (ProfileGrowth.zero (E := ℝ) 1).jets w
    refine ⟨C,hC,fun cell p ht => ?_⟩
    rw [orderedJet,show partialD i (fun _ : Plane => cosh (cellMidpoint cell)) = 0 by funext z; simp [partialD]]
    exact h cell p ht

def modelC (g : Geometry) (c : Cell) (p : Plane) :=
  cosh (cellMidpoint c) • deriv (seedY g.seed g.c) p.1

theorem modelC_growth (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) :
    ProfileGrowth 0 (modelC g) := by
  have h := (midpoint_growth.mul sech_growth).smul
    (seed_scaled_acceleration_profile g.seed hg.2.1 hg.2.2.1)
  convert h using 1
  funext cell p
  rw [smul_smul,Pi.mul_apply,mul_assoc,inv_mul_cancel₀ (cosh_pos _).ne',mul_one]
  rfl

def scaledTimeError (g : Geometry) (F : Surface) (n : ℕ) (cell : Cell) : Plane → V 4 :=
  cosh (cellMidpoint cell) • (timeTangent F n cell - fun p => seedY g.seed g.c p.1)

theorem scaledTimeError_limit (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (L : ℕ) (hL : 1 ≤ L) :
    let F := (constructed g.seed g.speed g.c g.E).F L
    ProfileJetLimit (fun n => scaledTimeError g (F n) n) (fun _ _ => 0) := by
  let F := (constructed g.seed g.speed g.c g.E).F L
  have hY := (seedY_smooth g.seed hg.2.1 hg.2.2.1).comp
    (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : Plane → ℝ))
  apply limit_of_remainder (fun n c => contDiff_const.smul
    ((tangent_smooth (constructed_expansion _ _ _ _ hg L n).smooth n c).1.sub hY)) (ProfileGrowth.const 0)
  intro j h
  obtain ⟨C,hC,H⟩ := fast_tangent_jet_bound g hg L hL j h
  refine ⟨16*C,by positivity,fun N hN c p hp => ?_⟩
  let k := frequency N c
  let a := cosh p.1
  let A := cosh (cellMidpoint c)
  let D := timeTangent (F N) N c - fun p => seedY g.seed g.c p.1
  have hs : mixedD j h (A • D) = A • mixedD j h D := by
    have hid (u : Plane → V 4) : physicalPullback 1 u = u := by funext p; simp [physicalPullback]
    simpa only [hid,one_pow,mul_one] using mixedD_scaledPullback (by norm_num : (0:ℝ) < 1) A D j h
  change ‖mixedD j h ((A • D) - 0) p‖ ≤ _
  rw [sub_zero,hs, Pi.smul_apply,norm_smul, Real.norm_eq_abs, abs_of_pos (cosh_pos _)]
  have hn : 0 < (N:ℝ) := by exact_mod_cast (zero_lt_one.trans_le hN)
  have hk : 0 < k := frequency_pos hN c
  have ha : 0 < a := cosh_pos _
  have he : a^3 ≤ 4 * multiplier c :=
    (pow_le_pow_right₀ (one_le_cosh p.1) (by decide : 3 ≤ 8)).trans (cell_frequency_bounds c p.1 hp).1
  calc
    _ ≤ (4*a)*(C*k⁻¹*a^2) := mul_le_mul
      (cell_cosh_comparable c (belongs_cellMidpoint c) hp) (H N hN c p hp).1 (norm_nonneg _) (by positivity)
    _ = (4*C*a^3)/k := by ring
    _ ≤ 16*C/N := by
      rw [div_le_div_iff₀ hk hn]
      dsimp only [k,frequency]
      convert mul_le_mul_of_nonneg_left he (show 0 ≤ 4*C*N by positivity) using 1 <;> ring

end HyperbolicPlane.Profiles.Planar
