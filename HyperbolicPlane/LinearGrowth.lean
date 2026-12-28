import HyperbolicPlane.AngularGrowth
import HyperbolicPlane.WeightedApproximation

/-! Linear operations in the two Gram solves and the normal projection of §3.2. -/
noncomputable section
open scoped ContDiff Matrix
namespace HyperbolicPlane.Profiles.ProfileGrowth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem neg {d : ℤ} {f : Cell → Plane → E} (hf : ProfileGrowth d f) :
    ProfileGrowth d (fun c => -f c) := hf.clm (-(ContinuousLinearMap.id ℝ E))

theorem sub {d : ℤ} {f g : Cell → Plane → E} (hf : ProfileGrowth d f) (hg : ProfileGrowth d g) :
    ProfileGrowth d (fun c => f c - g c) := by simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem const_smul {d : ℤ} {f : Cell → Plane → E} (hf : ProfileGrowth d f) (r : ℝ) :
    ProfileGrowth d (fun c => r • f c) := hf.clm (r • ContinuousLinearMap.id ℝ E)

theorem smul {n : ℕ} {d e : ℤ} {s : Cell → Plane → ℝ} {f : Cell → Plane → V n}
    (hs : ProfileGrowth d s) (hf : ProfileGrowth e f) :
    ProfileGrowth (d+e) (fun c p => s c p • f c p) :=
  pi (fun c => (hs.smooth c).smul (hf.smooth c)) (fun i => hs.mul (hf.component i))

theorem matVec {m n : ℕ} {d e : ℤ} {M : Cell → Plane → Matrix (Fin m) (Fin n) ℝ}
    {v : Cell → Plane → V n} (hM : ∀ i j, ProfileGrowth d (fun c p => M c p i j))
    (hv : ProfileGrowth e v) : ProfileGrowth (d+e) (fun c p => M c p *ᵥ v c p) := by
  have h (i : Fin m) : ProfileGrowth (d+e) (fun c p => (M c p *ᵥ v c p) i) :=
    sum Finset.univ _ fun j _ => (hM i j).mul (hv.component j)
  exact pi (fun c => contDiff_pi.mpr (fun i => (h i).smooth c)) h

theorem lift {d : ℤ} {E : Frame} {v : Cell → Plane → V 2}
    (hE : ∀ i, ProfileGrowth 0 (fun _ (p : Plane) => E p.1 i)) (hv : ProfileGrowth d v) :
    ProfileGrowth d (fun c p => liftVec E p.1 (v c p)) := by
  simpa only [add_zero,Pi.add_def,liftVec] using
    (((hv.component 0).smul (hE 0)).add ((hv.component 1).smul (hE 1)))

theorem coord {d : ℤ} {E : Frame} {v : Cell → Plane → V 4}
    (hE : ∀ i, ProfileGrowth 0 (fun _ (p : Plane) => E p.1 i)) (hv : ProfileGrowth d v) :
    ProfileGrowth d (fun c p => coordinates E p.1 (v c p)) := by
  have h (i : Fin 2) : ProfileGrowth d (fun c (p : Plane) => Profiles.dot (E p.1 i) (v c p)) := by
    simpa only [zero_add] using (hE i).dot hv
  exact pi (fun c => contDiff_pi.mpr (fun i => (h i).smooth c)) h

end HyperbolicPlane.Profiles.ProfileGrowth

namespace HyperbolicPlane.Profiles

/-- Linearity of the simultaneous Gram solution in the two prescribed scalar pairings. -/
theorem dualCombination_linear (u v : V 4) (a b : ℝ) : dualCombination u v a b =
    a • dualCombination u v 1 0 + b • dualCombination u v 0 1 := by
  funext i
  simp [dualCombination,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  ring

/-- The normal projector averaged as a matrix before taking its matrix inverse. -/
def averagedProjector (g : Geometry) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => mean (fun u => Qnormal g t u i j)

/-- Normalized leading data used by the quantitative profile recursion. These are
statements about the seed, frame and leading angular field only. -/
structure LeadingGrowth (g : Geometry) : Prop where
  frame : ∀ i, ProfileGrowth 0 (fun _ (p : Plane) => g.E p.1 i)
  velocity : ProfileGrowth 1 (fun cell (p : Plane) => Profiles.velocity (inCell g cell) p.1 p.2)
  inverseRadiusSq : ProfileGrowth (-2) (fun _ (p : Plane) => ((radius g p.1)^2)⁻¹)
  slowDual : ∀ (a b : ℝ), ProfileGrowth 0 (fun _ (p : Plane) =>
    dualCombination (seedY g.seed g.c p.1) (g.c • e₁) a b)
  curvatureDual : ∀ (a b : ℝ), ProfileGrowth 0 (fun _ (p : Plane) =>
    dualCombination (seedY g.seed g.c p.1) (deriv (seedY g.seed g.c) p.1) a b)
  projector : ∀ i j, ProfileGrowth 0 (fun cell (p : Plane) => Qnormal (inCell g cell) p.1 p.2 i j)
  inverseMean : ∀ i j, ProfileGrowth 0 (fun cell (p : Plane) =>
    (averagedProjector (inCell g cell) p.1)⁻¹ i j)

theorem LeadingGrowth.projected {g : Geometry} (H : LeadingGrowth g) :
    ProfileGrowth 0 (fun _ (p : Plane) => projectedV g p.1) :=
  (ProfileGrowth.coord H.frame (ProfileGrowth.const (g.c • e₁))).lift H.frame

theorem LeadingGrowth.full {g : Geometry} (H : LeadingGrowth g) :
    ProfileGrowth 1 (fun cell (p : Plane) => fullX (inCell g cell) p.1 p.2) := by
  exact (((ProfileGrowth.const (g.c • e₁)).sub H.projected).mono (show (0:ℤ) ≤ 1 by decide)).add H.velocity

theorem ProfileGrowth.dual {d : ℤ} {u v : Cell → Plane → V 4} {a b : Cell → Plane → ℝ}
    (hdual : ∀ x y : ℝ, ProfileGrowth 0 (fun c p => dualCombination (u c p) (v c p) x y))
    (ha : ProfileGrowth d a) (hb : ProfileGrowth d b) :
    ProfileGrowth d (fun c p => dualCombination (u c p) (v c p) (a c p) (b c p)) := by
  have he : (fun c p => dualCombination (u c p) (v c p) (a c p) (b c p)) =
      fun c p => a c p • dualCombination (u c p) (v c p) 1 0 +
        b c p • dualCombination (u c p) (v c p) 0 1 :=
    funext fun c => funext fun p => dualCombination_linear .. 
  rw [he]
  simpa only [add_zero,Pi.add_def] using (ha.smul (hdual 1 0)).add (hb.smul (hdual 0 1))

end HyperbolicPlane.Profiles
