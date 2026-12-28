import Manuscript.Prescribe.Velocity

/-! The normalized inner circle and the straight outer part of each collar. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff Real Interval
open HyperbolicSpace.Annulus HyperbolicSpace.Ribbon
namespace Manuscript.Prescribe

variable {δ a u : ℝ} {ρ w : Profile}

abbrev one : Profile := fun _ => 1

theorem speed_one (k : ℕ) (u : ℝ) : speed k one one u = 1 := by
  simp [speed,one,root_eq (by norm_num : (1:ℝ)/2 ≤ 1)]

theorem height_one (hδ : 0 < δ) (k : ℕ) (hu : |u-a| ≤ 1/2) :
    height δ a k one one u = h δ (u-a) := by
  have he (x : ℝ) (hx : x ∈ uIcc a u) :
      HasDerivAt (fun y => h δ (y-a)) (horizontal δ a k one one x) x := by
    simpa [horizontal, speed_one, phase_inner δ ((abs_sub_left_of_mem_uIcc hx).trans hu), h₁]
      using (hasDerivAt_h hδ (x-a)).comp x ((hasDerivAt_id' x).sub_const a)
  unfold height primitive
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt he
    ((horizontal_smooth contDiff_const contDiff_const δ a k).continuous.intervalIntegrable ..)]
  simp [h]

theorem rise_one (hδ : 0 < δ) (k : ℕ) (hu : |u-a| ≤ 1/2) :
    rise δ a k one one u = z δ (u-a) := by
  have he (x : ℝ) (hx : x ∈ uIcc a u) :
      HasDerivAt (fun y => z δ (y-a)) (vertical δ a k one one x) x := by
    simpa [vertical, speed_one, phase_inner δ ((abs_sub_left_of_mem_uIcc hx).trans hu), z₁]
      using (hasDerivAt_z hδ (x-a)).comp x ((hasDerivAt_id' x).sub_const a)
  unfold rise primitive
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt he
    ((vertical_smooth contDiff_const contDiff_const δ a k).continuous.intervalIntegrable ..)]
  simp [z]

theorem height_outer (hρ : goodProfile ρ) (hw : goodProfile w)
    (δ a u v : ℝ) (k : ℕ) (huv : ∀ s ∈ uIcc v u, 3/4 ≤ |s-a|) :
    height δ a k ρ w u = height δ a k ρ w v := by
  have he (x : ℝ) (hx : x ∈ uIcc v u) :
      HasDerivAt (height δ a k ρ w) (0:ℝ) x := by
    simpa [horizontal,phase_outer δ (huv x hx)] using height_deriv hρ.1 hw.1 δ a k x
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun _ => (0:ℝ)) he
    intervalIntegrable_const
  exact sub_eq_zero.mp (by simpa using h.symm)

theorem rise_outer (hρ : goodProfile ρ) (hw : goodProfile w)
    (δ a u : ℝ) (k : ℕ) (hu : 3/4 ≤ |u-a|) :
    HasDerivAt (rise δ a k ρ w) (Real.sqrt (ρ u ^ 2 - (deriv w u / 3^k)^2)) u := by
  simpa [vertical,phase_outer δ hu,speed_eq hρ hw] using rise_deriv hρ.1 hw.1 δ a k u

/-- Index k=0 is the first circular end and k=1 the last. -/
def circle (k : ℕ) (w H Z : Profile) (p : Plane) : Vec :=
  ![(-1:ℝ)^k * (1/3^k) * w p.1 * Real.cos (3^k*p.2),
    (1/3^k) * w p.1 * Real.sin (3^k*p.2), (-1:ℝ)^k * H p.1, Z p.1]

def collar (δ a : ℝ) (k : ℕ) (ρ w : Profile) : Surface :=
  circle k w (height δ a k ρ w) (rise δ a k ρ w)

theorem collar_periodic (δ a : ℝ) (k : ℕ) (ρ w : Profile) :
    IsPeriodic (collar δ a k ρ w) := by
  intro u t
  have hm : (3:ℝ)^k*(t+2*π) = 3^k*t + ((3:ℕ)^k : ℕ) * (2*π : ℝ) := by
    push_cast
    ring
  simp only [collar,circle,hm,Real.cos_add_nat_mul_two_pi,Real.sin_add_nat_mul_two_pi]

theorem collar_equivariant (δ a : ℝ) (k : ℕ) (ρ w : Profile) :
    IsEquivariant (collar δ a k ρ w) := by
  intro p i
  fin_cases i <;> simp [collar,circle,HyperbolicSpace.Annulus.reflect,reflectionSign]

theorem collar_first (hδ : 0 < δ) (hu : |u| ≤ 1/2) (t : ℝ) :
    collar δ 0 0 one one (u,t) = Annular.firstEnd δ u t := by
  have hu' : |u-0| ≤ 1/2 := by simpa using hu
  simp [collar,circle,height_one hδ _ hu',rise_one hδ _ hu',Annular.firstEnd,one]

theorem collar_last (hδ : 0 < δ) (M : ℕ) (hu : |u - M * (2*π*δ)| ≤ 1/2) (t : ℝ) :
    collar δ (M * (2*π*δ)) 1 one one (u,t) = Annular.lastEnd δ u t := by
  simp only [collar,circle,height_one hδ _ hu,rise_one hδ _ hu,
    (h_periodic hδ).sub_nat_mul_eq,(z_periodic hδ).sub_nat_mul_eq]
  funext i
  fin_cases i <;> simp [Annular.lastEnd,one] <;> ring

variable {ι : Type} {L : Filter ι} {R W : ι → Profile}

theorem collar_limit (hr : JetLimit L R ρ) (hw : JetLimit L W w) (δ a : ℝ) (k : ℕ) :
    JetLimit L (fun t => collar δ a k (R t) (W t)) (collar δ a k ρ w) := by
  have hx := JetLimit.fixed L (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (n := ∞))
  have hw' := hw.comp hx
  have hH := (height_limit hr hw δ a k).comp hx
  have hZ := (rise_limit hr hw δ a k).comp hx
  apply JetLimit.pi
  intro i
  fin_cases i
  · exact ((JetLimit.const L ((-1:ℝ)^k * (1/3^k))).mul hw').mul
      (JetLimit.fixed L (f₀ := fun p : Plane => Real.cos (3^k*p.2)) (by fun_prop))
  · exact ((JetLimit.const L ((1:ℝ)/3^k)).mul hw').mul
      (JetLimit.fixed L (f₀ := fun p : Plane => Real.sin (3^k*p.2)) (by fun_prop))
  · exact (JetLimit.const L ((-1:ℝ)^k)).mul hH
  · exact hZ

theorem collar_smooth (hρ : ContDiff ℝ ∞ ρ) (hw : ContDiff ℝ ∞ w) (δ a : ℝ) (k : ℕ) :
    ContDiff ℝ ∞ (collar δ a k ρ w) :=
  (collar_limit (JetLimit.fixed (atTop : Filter ℕ) hρ) (JetLimit.fixed _ hw) δ a k).limitSmooth

end Manuscript.Prescribe
