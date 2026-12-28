import Manuscript.Planar.CellGluing

/-! The actual smooth cellwise ansatz, including its centered coefficients and initial condition. -/
noncomputable section
open scoped ContDiff Interval
namespace HyperbolicPlane.Profiles.Planar

open CollarRecursion

private def slowIntegrand (g : Geometry) (L N : ℕ) (t : ℝ) : V 4 :=
  seedY g.seed g.c t + ∑ i ∈ Finset.Icc 1 L,
    (inverseFrequency N (cellAt t))^i • (coefficients (inCell g (cellAt t)) L).m i t

private theorem slowIntegrand_smooth (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (L N : ℕ) : ContDiff ℝ ∞ (slowIntegrand g L N) := by
  refine (seedY_smooth _ hg.2.1 hg.2.2.1).add (ContDiff.sum fun i _ => ?_)
  have h := ((gluedTerm_smooth g hg L N i).comp (contDiff_id.prodMk
    (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => (0:ℝ))))).fst
  simpa only [gluedTerm,termAt,Function.comp_def,inverseFrequency,Nat.cast_mul] using h

private theorem slowCurve_hasDerivAt (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (L N : ℕ) (t : ℝ) : HasDerivAt (slowCurve g.seed g.speed g.c g.E L N) (slowIntegrand g L N t) t := by
  have hc := (slowIntegrand_smooth g hg L N).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable ..)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem slowCurve_smooth (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (L N : ℕ) :
    ContDiff ℝ ∞ (slowCurve g.seed g.speed g.c g.E L N) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun t => (slowCurve_hasDerivAt g hg L N t).differentiableAt, ?_⟩
  rw [show deriv (slowCurve g.seed g.speed g.c g.E L N) = slowIntegrand g L N from
    funext fun t => (slowCurve_hasDerivAt g hg L N t).deriv]
  exact slowIntegrand_smooth g hg L N

private theorem constructed_eq_glued (g : Geometry) (L N : ℕ) (p : Plane) :
    (constructed g.seed g.speed g.c g.E).F L N p =
      WithLp.toLp 2 (slowCurve g.seed g.speed g.c g.E L N p.1 + (g.c*p.2) • e₁ +
        ∑ i ∈ Finset.Icc 1 L, (gluedTerm g L N i p).2) := by
  simp only [constructed,gluedTerm,termAt,inverseFrequency,Nat.cast_mul,div_inv_eq_mul,mul_comm p.2]
  rfl

/-- Equation (3.7), including global smoothness and zero mean at shared endpoints, for
the very family used by the tube and inverse theorems. -/
theorem constructed_expansion (s : Seed) (twist c : ℝ) (E : Frame)
    (hg : Admissible s twist c E) (L N : ℕ) :
    Expansion s twist c E (constructed s twist c E) L N := by
  let g : Geometry := ⟨s,twist,c,E,.center⟩
  have hslow := slowCurve_smooth g hg L N
  constructor
  · let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
    have hsum : ContDiff ℝ ∞ (fun p : Plane => ∑ i ∈ Finset.Icc 1 L, (gluedTerm g L N i p).2) :=
      ContDiff.sum fun i _ => (gluedTerm_smooth g hg L N i).snd
    have h : ContDiff ℝ ∞ (fun p : Plane => e (slowCurve s twist c E L N p.1 +
        (c*p.2) • e₁ + ∑ i ∈ Finset.Icc 1 L, (gluedTerm g L N i p).2)) := e.contDiff.comp (((hslow.comp contDiff_fst).add
      ((contDiff_const.mul contDiff_snd).smul (contDiff_const (c := e₁)))).add hsum)
    convert h using 1
    exact funext fun p => constructed_eq_glued g L N p
  · exact hslow
  · simp [constructed,slowCurve,gamma]
  · intro cell i _ p _
    exact ((coefficients_regular (g := inCell g cell) hg L).osc i).smooth.contDiffAt
  · intro cell i _ t _
    exact ((coefficients_regular (g := inCell g cell) hg L).slow i).contDiffAt
  · intro cell p hc
    rw [show (constructed s twist c E).F L N p = _ from constructed_eq_glued g L N p]
    simp_rw [fun i => gluedTerm_on_cell g hg L N i cell p hc]
    rfl
  · intro cell t hc
    rw [show deriv ((constructed s twist c E).slow L N) t = _ from (slowCurve_hasDerivAt g hg L N t).deriv]
    apply congrArg (seedY s c t + ·)
    apply Finset.sum_congr rfl
    intro i _
    have h := congrArg Prod.fst (gluedTerm_on_cell g hg L N i cell (t,0) hc)
    simpa only [gluedTerm,termAt,inverseFrequency,Nat.cast_mul] using h
  · intro cell i _ t _
    exact ((coefficients_regular (g := inCell g cell) hg L).osc i).periodic t
  · intro cell i _ t _
    exact coefficients_mean_zero (g := inCell g cell) hg L i t
  · intro cell t _ u
    exact congrFun (coeff_U_one (inCell g cell) L) (t,u)

/-- The remaining work in Proposition 3.1 consists of the six quantitative fields of Bounds. -/
theorem constructed_approximates_iff_bounds (s : Seed) (twist c : ℝ) (E : Frame)
    (hg : Admissible s twist c E) :
    Approximates s twist c E (constructed s twist c E) ↔
      ∀ L ≥ 2, Bounds s c (constructed s twist c E) L :=
  ⟨fun h L hL => (h L hL).2, fun h L hL => ⟨fun N _ => constructed_expansion s twist c E hg L N, h L hL⟩⟩

end HyperbolicPlane.Profiles.Planar
