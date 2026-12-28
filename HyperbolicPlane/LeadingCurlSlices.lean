import HyperbolicPlane.LimitRelation

/-! Nonvanishing of the limiting curl on each genuine leading angular slice, (5.10). -/
noncomputable section
open Real Set
namespace HyperbolicPlane.Profiles

def leadingB (g : Geometry) (cell : Cell) (t θ : ℝ) : ℝ := leadingRelation g cell t θ 3 / 2
def leadingU (g : Geometry) (cell : Cell) (t θ : ℝ) : ℝ := leadingRelation g cell t θ 1

theorem leadingB_eq_zero_iff (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (cell : Cell) (t θ : ℝ)
    (hdet : (leadingFrame g cell t θ).det ≠ 0) :
    leadingB g cell t θ = 0 ↔ deriv (totalPhase (inCell g cell) t) θ = 0 := by
  let G := inCell g cell
  let m := dot (angularPerp G t θ) (deriv (fun u => modelTangent g cell (u,θ)) t)
  let r := radius G t/cosh (cellMidpoint cell)
  have hm : m ≠ 0 := by
    intro he
    have H := leadingFrame_det_sq g hg cell t θ
    change (leadingFrame g cell t θ).det^2 = _ * r^2 * m^2 at H
    rw [he] at H
    simpa [hdet] using H
  have hr : 0 < r := div_pos (hg.2.2.2.2 t).1 (cosh_pos _)
  have H := leadingRelation_transverse g hg cell t θ hdet
  change leadingRelation g cell t θ 3*m = -(r*deriv (totalPhase G t) θ) at H
  unfold leadingB
  constructor
  · intro hz
    have h : leadingRelation g cell t θ 3 = 0 := by linarith
    rw [h,zero_mul,eq_comm,neg_eq_zero,mul_eq_zero] at H
    exact H.resolve_left hr.ne'
  · intro hz
    rw [hz,mul_zero,neg_zero,mul_eq_zero] at H
    rw [H.resolve_right hm,zero_div]

theorem leadingB_alternatives (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (cell : Cell) (t : ℝ)
    (hdet : ∀ θ, (leadingFrame g cell t θ).det ≠ 0) :
    (∃ θ, leadingB g cell t θ = 0) ∧ ∃ θ, leadingB g cell t θ ≠ 0 := by
  let G := inCell g cell
  let f := profilePhase g.seed.amplitude (switching g.seed cell t) (bias G t)
  obtain ⟨⟨θ,hθ,hz⟩,⟨z,hn⟩⟩ := profilePhase_derivative_alternatives (s := switching g.seed cell t) g.seed.amplitude_gt (bias G t)
  have he (u : ℝ) : deriv (totalPhase G t) u = deriv f u := deriv_const_add _
  exact ⟨⟨θ,(leadingB_eq_zero_iff g hg cell t θ (hdet θ)).2 ((he θ).trans hz)⟩,
    ⟨z,fun h => hn ((he z).symm.trans ((leadingB_eq_zero_iff g hg cell t z (hdet z)).1 h))⟩⟩

/-- On each slice, including transition endpoints, the genuine coefficient functions
give a nonzero analytic leading curl for every real connection coefficient κ. -/
theorem leading_slice_curl (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (cell : Cell) (t κ : ℝ)
    (hdet : ∀ θ, (leadingFrame g cell t θ).det ≠ 0) :
    let T := leadingAngularCurl (leadingB g cell t) (leadingU g cell t) κ
    AnalyticOnNhd ℝ T univ ∧ ∃ θ, T θ ≠ 0 := by
  have hb : AnalyticOnNhd ℝ (leadingB g cell t) univ := fun θ _ =>
    (leadingRelation_analytic g hg cell t θ (hdet θ) 3).div analyticAt_const (by norm_num : (2:ℝ) ≠ 0)
  have hu : AnalyticOnNhd ℝ (leadingU g cell t) univ := fun θ _ => leadingRelation_analytic g hg cell t θ (hdet θ) 1
  obtain ⟨hz,hn⟩ := leadingB_alternatives g hg cell t hdet
  exact ⟨analyticOnNhd_leadingAngularCurl κ hb hu,leadingAngularCurl_nonzero κ hb hu hz hn⟩

end HyperbolicPlane.Profiles
