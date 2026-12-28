import Manuscript.Prescribe.Base

/-! Cutoffs on the fixed inner collars. They are identically one on the
whole exterior side of their attachment circle. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff Real
open HyperbolicSpace.Annulus
namespace Manuscript.Prescribe

namespace Base
variable (b : Base)

def cut (x : ℝ) := Real.smoothTransition (2 - 4*x/b.r)

theorem cut_smooth : ContDiff ℝ ∞ b.cut :=
  Real.smoothTransition.contDiff.comp (f := fun x => 2 - 4*x/b.r) (by fun_prop)

theorem cut_one {x : ℝ} (h : x < b.r/4) : b.cut x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have : 4*x/b.r ≤ 1 := (div_le_iff₀ b.hr).mpr (by linarith)
  linarith

theorem cut_zero {x : ℝ} (h : b.r ≤ x) : b.cut x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have : 2 ≤ 4*x/b.r := (le_div_iff₀ b.hr).mpr (by linarith [b.hr])
  linarith

def patch (ρ w : Profile) (p : Plane) : Vec :=
  b.Z p + b.cut p.1 • (collar b.δ 0 0 ρ w p - b.Z p)
    + b.cut (b.T-p.1) • (collar b.δ b.T 1 ρ w p - b.Z p)

theorem patch_one : b.patch one one = b.Z := by
  funext p
  have h₁ : b.cut p.1 • (collar b.δ 0 0 one one p - b.Z p) = 0 := by
    rcases lt_or_ge p.1 b.r with h|h
    · simp [← b.left p h]
    · simp [b.cut_zero h]
  have h₂ : b.cut (b.T-p.1) • (collar b.δ b.T 1 one one p - b.Z p) = 0 := by
    rcases lt_or_ge (b.T-p.1) b.r with h|h
    · simp [← b.right p (by linarith)]
    · simp [b.cut_zero h]
  rw [patch,h₁,h₂,add_zero,add_zero]

variable (ρ w : Profile)

theorem patch_left {p : Plane} (hp : p.1 < b.r/4) :
    b.patch ρ w p = collar b.δ 0 0 ρ w p := by
  rw [patch,b.cut_one hp,b.cut_zero (by linarith [b.hrT,b.hr] : b.r ≤ b.T-p.1),
    one_smul,zero_smul,add_zero]
  abel

theorem patch_right {p : Plane} (hp : b.T-p.1 < b.r/4) :
    b.patch ρ w p = collar b.δ b.T 1 ρ w p := by
  rw [patch,b.cut_one hp,b.cut_zero (by linarith [b.hrT,b.hr] : b.r ≤ p.1),
    one_smul,zero_smul,add_zero]
  abel

theorem left_germ {p : Plane} (hp : p.1 ≤ 0) :
    b.patch ρ w =ᶠ[𝓝 p] collar b.δ 0 0 ρ w := by
  filter_upwards [continuousAt_fst.eventually
    (gt_mem_nhds (show p.1 < b.r/4 by linarith [b.hr]))] with q hq
  exact b.patch_left ρ w hq

theorem right_germ {p : Plane} (hp : b.T ≤ p.1) :
    b.patch ρ w =ᶠ[𝓝 p] collar b.δ b.T 1 ρ w := by
  filter_upwards [continuousAt_fst.eventually
    (lt_mem_nhds (show b.T-b.r/4 < p.1 by linarith [b.hr]))] with q hq
  exact b.patch_right ρ w (by linarith)

theorem patch_periodic : IsPeriodic (b.patch ρ w) := by
  intro u t
  simp only [patch,b.period u t,collar_periodic b.δ 0 0 ρ w u t,
    collar_periodic b.δ b.T 1 ρ w u t]

theorem patch_equivariant : IsEquivariant (b.patch ρ w) := by
  intro p i
  simp only [patch,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,
    b.equiv p i,collar_equivariant b.δ 0 0 ρ w p i,collar_equivariant b.δ b.T 1 ρ w p i]
  rw [show (reflect p).1 = p.1 from rfl]
  ring

variable {ρ w} {ι : Type} {L : Filter ι} {R W : ι → Profile}

theorem patch_limit (hr : JetLimit L R ρ) (hw : JetLimit L W w) :
    JetLimit L (fun t => b.patch (R t) (W t)) (b.patch ρ w) := by
  have hz := JetLimit.fixed L b.smooth
  have hl := JetLimit.fixed L (b.cut_smooth.comp (f := fun p : Plane => p.1) contDiff_fst)
  have hu := JetLimit.fixed L
    (b.cut_smooth.comp (f := fun p : Plane => b.T-p.1) (contDiff_const.sub contDiff_fst))
  exact (hz.add (hl.smul ((collar_limit hr hw b.δ 0 0).sub hz))).add
    (hu.smul ((collar_limit hr hw b.δ b.T 1).sub hz))

theorem patch_smooth (hρ : ContDiff ℝ ∞ ρ) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (b.patch ρ w) :=
  (b.patch_limit (JetLimit.fixed (atTop : Filter ℕ) hρ) (JetLimit.fixed _ hw)).limitSmooth

end Base
end Manuscript.Prescribe
