import HyperbolicSpace.Core
import HyperbolicSpace.ProfileControl
import HyperbolicSpace.Slow
import HyperbolicSpace.Radial
import HyperbolicSpace.Small

/-! Warped annulus in ruling coordinates. First choose a sufficiently long
interval, then let the warp parameter tend to zero from above. -/

noncomputable section
open Filter Set
open scoped ContDiff Real Topology Matrix

namespace HyperbolicSpace.Warp

open Annulus Ribbon Blocks

abbrev Param := ℝ × ℝ

def regime : Filter Param := (atTop : Filter ℝ).curry (𝓝[>] 0)

def width (t : Param) := 3*t.1

def path (t : Param) (u : ℝ) := (π/2) * Real.smoothTransition (t.1⁻¹ * u + (-1))

def collars (t : Param) : Set ℝ := Ioo (-1) 1 ∪ Ioo (width t - 1) (width t + 1)

def exponent (t : Param) : ℝ → ℝ := radial (width t) (fun _ => t.2)

def w (t : Param) (u : ℝ) := Real.exp (exponent t u)

def ratio (l : ℝ) := Real.cos l ^ 2 + Real.sin l ^ 2 / 9

def radicand (B : ℝ) (t : Param) (u : ℝ) :=
  1 - (B + ratio (path t u)) * t.2^2 * w t u ^ 2

def speedChange (B : ℝ) (t : Param) (u : ℝ) := Real.sqrt (radicand B t u) - 1

def displacement (B : ℝ) (f : ℝ → ℝ) (t : Param) :=
  radial (width t) (fun u => speedChange B t u * f u)

def initial (δ : ℝ) (t : Param) := slow δ (path t)

def adjust (B δ : ℝ) (t : Param) (p : Plane) : Vec :=
  join4 ((w t p.1 - 1) • gamma (path t p.1) p.2 +
    displacement B (h₁ δ) t p.1 • binormal (path t p.1) p.2)
    (displacement B (z₁ δ) t p.1)

def phase (δ : ℝ) (t : Param) := angle δ (path t)

def target (B δ : ℝ) (t : Param) : Tensor :=
  ![fun p => (1 - B*t.2^2*w t p.1^2) + w t p.1^2 * du (phase δ t) p ^ 2,
    fun p => w t p.1^2 * du (phase δ t) p * da (phase δ t) p,
    fun p => w t p.1^2 * da (phase δ t) p ^ 2]

theorem eventually_width : ∀ᶠ t in regime, 2 ≤ t.1 ∧ 0 < width t := by
  rw [regime, eventually_curry_iff]
  filter_upwards [eventually_ge_atTop 2] with T hT
  exact .of_forall fun _ => ⟨hT, by unfold width; dsimp; linarith⟩

theorem path_smooth (t : Param) : ContDiff ℝ ∞ (path t) :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).add contDiff_const))

theorem path_range (t : Param) (u : ℝ) : path t u ∈ Icc (0:ℝ) (π/2) :=
  ⟨mul_nonneg (by positivity) (Real.smoothTransition.nonneg _),
    mul_le_of_le_one_right (by positivity) (Real.smoothTransition.le_one _)⟩

theorem controlled_path : Controlled regime (fun t p => path t p.1) := by
  apply (controlled_const regime (π/2)).mul
  apply controlled_transition (L := regime) (fun t => t.1⁻¹) (fun _ => -1)
  filter_upwards [eventually_width] with t ht
  rw [abs_of_pos (inv_pos.mpr (by linarith [ht.1] : 0 < t.1))]
  exact inv_le_one_of_one_le₀ (by linarith [ht.1])

theorem exponent_eq {t : Param} {u : ℝ} (hu : u ∈ Icc (-1) (width t+1)) (hU : 0 < width t) :
    exponent t u = t.2 * u := by
  unfold exponent radial
  have h₀ : (0:ℝ) ∈ Icc (-1) (width t+1) := ⟨by norm_num,by linarith⟩
  have h : Set.uIcc 0 u ⊆ Icc (-1) (width t+1) :=
    uIcc_subset_Icc h₀ hu
  rw [intervalIntegral.integral_congr (g := fun _ => t.2)
    (fun v hv => by rw [window_one (h hv), one_mul])]
  simp [mul_comm]

end HyperbolicSpace.Warp
