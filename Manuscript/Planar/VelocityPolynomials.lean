import Manuscript.Planar.SlowEstimates
import Manuscript.Planar.MetricCancellation
import HyperbolicPlane.PhysicalScaling

/-! The actual physical velocity polynomials used in Proposition 3.1. -/
noncomputable section
open scoped ContDiff
namespace HyperbolicPlane.Profiles.Planar
open CollarRecursion

private abbrev toAmbient := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm

private def cellPosition (g : Geometry) (L N : ℕ) (p : Plane) : V 4 :=
  let k : ℝ := N * (multiplier g.cell : ℝ)
  slowCurve g.seed g.speed g.c g.E L N p.1 + (g.c*p.2) • e₁ +
    ∑ i ∈ Finset.Icc 1 L, (k⁻¹)^i • physicalPullback k ((coefficients g L).U i) p

private theorem cellPosition_smooth (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (L N : ℕ) :
    ContDiff ℝ ∞ (cellPosition g L N) := by
  have ha := coefficients_regular (g := g) hg L
  apply (((slowCurve_smooth g hg L N).comp contDiff_fst).add ((contDiff_const.mul contDiff_snd).smul contDiff_const)).add
  exact ContDiff.sum fun i _ => contDiff_const.smul ((ha.osc i).smooth.comp
    (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)))

private theorem coord_time {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : Plane → X}
    (hf : ContDiff ℝ ∞ f) (t u : ℝ) : HasDerivAt (fun s => f (s,u)) (dt f (t,u)) t :=
  (hf.differentiable (by simp) (t,u)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t u))

private theorem coord_angle {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : Plane → X}
    (hf : ContDiff ℝ ∞ f) (t u : ℝ) : HasDerivAt (fun s => f (t,s)) (dx f (t,u)) u :=
  (hf.differentiable (by simp) (t,u)).hasFDerivAt.comp_hasDerivAt u
    ((hasDerivAt_const u t).prodMk (hasDerivAt_id u))

private theorem shifted_sum {X : Type} [AddCommMonoid X] (L : ℕ) (f : ℕ → X) :
    ∑ i ∈ Finset.Icc 1 L, f i = ∑ j ∈ Finset.range L, f (j+1) := by
  rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

private theorem split_fast_sum (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (L : ℕ)
    (hL : 1 ≤ L) {k : ℝ} (hk : 0 < k) (p : Plane) :
    g.c • e₁ + ∑ i ∈ Finset.Icc 1 L, (k⁻¹)^i • (k • dx ((coefficients g L).U i) p) =
      fullX g p.1 p.2 + ∑ j ∈ Finset.Ico 1 L, (k⁻¹)^j • x (coefficients g L) j p := by
  rw [shifted_sum]
  simp_rw [smul_smul, pow_succ, mul_assoc, inv_mul_cancel₀ hk.ne',mul_one]
  have hzero := (first_velocity_pairings g hg L p.1 p.2).2
  change g.c • e₁ + ∑ j ∈ Finset.range L, (k⁻¹)^j • x (coefficients g L) j p = _
  rw [← Nat.Ico_zero_eq_range, ← Finset.insert_Ico_succ_left_eq_Ico (show 0 < L by omega),
    Finset.sum_insert (by simp), pow_zero, one_smul, ← add_assoc]
  rw [← hzero]; rfl

/-- The slow velocity has degrees 0 through L. The physical fast velocity has degrees
0 through L−1, with the same formula at every common cell endpoint. -/
theorem physical_velocities (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (L N : ℕ) (hL : 1 ≤ L) (hN : 1 ≤ N) (p : Plane) (hc : belongs g.cell p.1) :
    let k : ℝ := N * (multiplier g.cell : ℝ)
    let q : Plane := (p.1,k*p.2)
    let a := coefficients g L
    let F := (constructed g.seed g.speed g.c g.E).F L N
    dt F p = WithLp.toLp 2 (seedY g.seed g.c p.1 + ∑ i ∈ Finset.Icc 1 L, k⁻¹^i • y a i q) ∧
    dx F p = WithLp.toLp 2 (fullX g p.1 q.2 + ∑ j ∈ Finset.Ico 1 L, k⁻¹^j • x a j q) := by
  let k : ℝ := N * (multiplier g.cell : ℝ)
  let a := coefficients g L
  let F := (constructed g.seed g.speed g.c g.E).F L N
  let Ψ := cellPosition g L N
  obtain ⟨t,u⟩ := p
  let q : Plane := (t,k*u)
  have hk : 0 < k := mul_pos (by exact_mod_cast (show 0 < N by omega)) (by exact_mod_cast multiplier_pos g.cell)
  have hA := (coefficients_regular hg L).osc
  have hΓ := slowCurve_smooth g hg L N
  have hΨ := cellPosition_smooth g hg L N
  have hZ := constructed_expansion g.seed g.speed g.c g.E hg L N
  have he (p : Plane) (hp : belongs g.cell p.1) : F p = toAmbient (Ψ p) := hZ.position g.cell p hp
  have hsf : ContDiff ℝ ∞ (fun p => toAmbient (Ψ p)) := toAmbient.contDiff.comp hΨ
  have hslow := hZ.slowVelocity g.cell t hc
  change deriv (slowCurve g.seed g.speed g.c g.E L N) t = _ at hslow
  have hG := (hΓ.differentiable (by simp) t).hasDerivAt
  rw [hslow] at hG
  have hi (i : ℕ) : HasDerivAt (fun s => k⁻¹^i • a.U i (s,k*u)) (k⁻¹^i • dt (a.U i) q) t :=
    (coord_time (hA i).smooth t (k*u)).const_smul (k⁻¹^i)
  have hj (i : ℕ) : HasDerivAt (fun r => k⁻¹^i • a.U i (t,k*r)) (k⁻¹^i • (k • dx (a.U i) q)) u :=
    by simpa only [mul_one, Function.comp_def] using
         (((coord_angle (hA i).smooth t (k*u)).scomp u ((hasDerivAt_id u).const_mul k)).const_smul (k⁻¹^i))
  have ht := (hG.add_const ((g.c*u) • e₁)).add
    (HasDerivAt.fun_sum (u := Finset.Icc 1 L) (fun i _ => hi i))
  have hx := ((((hasDerivAt_id u).const_mul g.c).smul_const e₁).const_add (slowCurve g.seed g.speed g.c g.E L N t)).add
    (HasDerivAt.fun_sum (u := Finset.Icc 1 L) (fun i _ => hj i))
  constructor
  · rw [show dt F (t,u) = dt (fun p => toAmbient (Ψ p)) (t,u) from partial_eq_on_cell hZ.smooth hsf g.cell he 0 _ hc]
    have hder := (coord_time hsf t u).unique (toAmbient.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t ht)
    refine hder.trans (congrArg (WithLp.toLp 2) ?_)
    change (seedY g.seed g.c t + ∑ i ∈ Finset.Icc 1 L, _ ) + ∑ i ∈ Finset.Icc 1 L, _ = _
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp [y, inverseFrequency, k, q, a, smul_add, constructed]
  · rw [show dx F (t,u) = dx (fun p => toAmbient (Ψ p)) (t,u) from partial_eq_on_cell hZ.smooth hsf g.cell he 1 _ hc]
    have hder := (coord_angle hsf t u).unique (toAmbient.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u hx)
    refine hder.trans ?_
    change WithLp.toLp 2 (((g.c*1) • e₁) + _) = _
    rw [mul_one]
    exact congrArg (WithLp.toLp 2) (split_fast_sum g hg L hL hk q)

end HyperbolicPlane.Profiles.Planar
