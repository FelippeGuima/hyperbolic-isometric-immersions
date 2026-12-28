import Manuscript.Planar.CenteredTime
import Manuscript.Planar.ProfileRegularity
import Manuscript.Planar.RadiusWeights
import Manuscript.Planar.SeedWeights

/-! Time growth of the leading velocity, the two plane solves and the
mean projector in the planar setting of §3. -/
noncomputable section
open scoped ContDiff Matrix
namespace HyperbolicPlane.Profiles.Planar
def averagedProjector (g : Geometry) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => mean (fun u => Qnormal g t u i j)

/-- Normalized leading data used by the quantitative profile recursion. These are
statements about the seed, frame and leading angular field only. -/
structure LeadingGrowth (g : Geometry) : Prop where
  frame : ∀ i, ProfileGrowth 0 (fun _ (p : Plane) => g.E p.1 i)
  velocity : ProfileGrowth 1 (fun cell (p : Plane) => Planar.velocity (inCell g cell) p.1 p.2)
  inverseRadiusSq : ProfileGrowth (-2) (fun _ (p : Plane) => ((radius g p.1)^2)⁻¹)
  slowDual : ∀ (a b : ℝ), ProfileGrowth 0 (fun _ (p : Plane) =>
    dualCombination (seedY g.seed g.c p.1) (g.c • e₁) a b)
  curvatureDual : ∀ (a b : ℝ), ProfileGrowth 1 (fun _ (p : Plane) =>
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


theorem dualWithLoss {d : ℤ} {u v : Cell → Plane → V 4} {a b : Cell → Plane → ℝ}
    (hdual : ∀ x y : ℝ, ProfileGrowth 1 (fun c p => dualCombination (u c p) (v c p) x y))
    (ha : ProfileGrowth d a) (hb : ProfileGrowth d b) :
    ProfileGrowth (d+1) (fun c p => dualCombination (u c p) (v c p) (a c p) (b c p)) := by
  have he : (fun c p => dualCombination (u c p) (v c p) (a c p) (b c p)) =
      fun c p => a c p • dualCombination (u c p) (v c p) 1 0 +
        b c p • dualCombination (u c p) (v c p) 0 1 :=
    funext fun c => funext fun p => dualCombination_linear ..
  rw [he]
  exact (ha.smul (hdual 1 0)).add (hb.smul (hdual 0 1))

private theorem smooth_loop_growth (f : Plane → V 2) (hf : ContDiff ℝ ∞ f)
    (hper : ∀ t, Function.Periodic (fun θ => f (t,θ)) (2*Real.pi)) (s : Seed) :
    ProfileGrowth 0 (fun cell p => f (switching s cell p.1,p.2)) := by
  let K := Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) (2*Real.pi)
  let b : Cell → Plane → Plane := fun c p => (switching s c p.1,p.2)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hb : BoundedJetsOn cellPeriod b :=
    (BoundedJetsOn.of_profile (switching_growth s) (fun _ _ hp => hp.1)).prodMk angle_bounded_on_period
  have hm (c : Cell) (p : Plane) (hp : p ∈ cellPeriod c) : b c p ∈ K :=
    ⟨switching_mem s hp.1,hp.2⟩
  exact profileGrowth_of_period (f := fun c p => f (switching s c p.1,p.2))
    (hb.compact_comp (F := f) hK hm
    (fun _ _ => hf.contDiffAt) (fun _ _ => hf.contDiffAt))
    (fun c t => hper (switching s c t))

theorem leading_velocity_growth (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (hf : ∀ i, ProfileGrowth 0 (fun _ (p : Plane) => g.E p.1 i)) :
    ProfileGrowth 1 (fun cell (p : Plane) => velocity (inCell g cell) p.1 p.2) ∧
    ProfileGrowth (-2) (fun _ (p : Plane) => ((radius g p.1)^2)⁻¹) := by
  obtain ⟨hR,hI⟩ := radius_weights g hg hf
  have hW := smooth_loop_growth (fun p => unitLoop p.1 p.2) unitLoop_smooth unitLoop_periodic g.seed
  exact ⟨hR.smul ((hW.rotate g.speed).lift hf),by
    simpa only [pow_two,mul_inv_rev,Pi.mul_apply] using hI.mul hI⟩

theorem leading_projector_growth (g : Geometry)
    (hf : ∀ i, ProfileGrowth 0 (fun _ (p : Plane) => g.E p.1 i))
    (hV : ProfileGrowth 1 (fun cell (p : Plane) => velocity (inCell g cell) p.1 p.2))
    (hI : ProfileGrowth (-2) (fun _ (p : Plane) => ((radius g p.1)^2)⁻¹)) (i j : Fin 2) :
    ProfileGrowth 0 (fun cell (p : Plane) => Qnormal (inCell g cell) p.1 p.2 i j) := by
  have hc := hV.coord hf
  have hh := (ProfileGrowth.const (if i=j then (1:ℝ) else 0)).sub (((hc.component i).mul (hc.component j)).mul hI)
  simpa only [Qnormal,div_eq_mul_inv,Pi.sub_apply,Pi.mul_apply] using hh

theorem averagedProjector_eq_model (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (t : ℝ) :
    averagedProjector g t = modelMean (switching g.seed g.cell t,g.speed*t) := by
  ext i j
  simp only [averagedProjector,modelMean,Qnormal_model hg]

/-- Inverting the angular average costs no power of cosh(t), in every derivative. -/
theorem inverse_mean_growth (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (hQ : ∀ i j, ProfileGrowth 0 (fun cell (p : Plane) => Qnormal (inCell g cell) p.1 p.2 i j)) (i j : Fin 2) :
    ProfileGrowth 0 (fun cell (p : Plane) => (averagedProjector (inCell g cell) p.1)⁻¹ i j) := by
  let M : Cell → Plane → Matrix (Fin 2) (Fin 2) ℝ := fun c p => averagedProjector (inCell g c) p.1
  obtain ⟨δ,hδ,hm⟩ := modelMean_margin
  apply ProfileGrowth.inv₂ (A := M) (fun i j => (hQ i j).mean) _ hδ _ i j
  · intro c p
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (mean_Qnormal_isUnit_all_switches (g := inCell g c) hg p.1))
  · intro c p hp
    rw [show M c p = _ from averagedProjector_eq_model (inCell g c) hg p.1]
    exact hm _ (switching_mem g.seed hp) _

theorem leadingGrowth_of_frame (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (hf : ∀ i, ProfileGrowth 0 (fun _ (p : Plane) => g.E p.1 i)) : LeadingGrowth g := by
  obtain ⟨hV,hR⟩ := leading_velocity_growth g hg hf
  have hQ := leading_projector_growth g hf hV hR
  exact ⟨hf,hV,hR,fun a b => (seed_gram_duals g.seed hg.2.1 hg.2.2.1 a b).1,
    fun a b => (seed_gram_duals g.seed hg.2.1 hg.2.2.1 a b).2,hQ,inverse_mean_growth g hg hQ⟩


theorem leadingGrowth (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) : LeadingGrowth g :=
  leadingGrowth_of_frame g hg (by
    rw [hg.2.2.2.2]
    exact fun i => ProfileGrowth.const (normalFrame 0 i))

end HyperbolicPlane.Profiles.Planar
