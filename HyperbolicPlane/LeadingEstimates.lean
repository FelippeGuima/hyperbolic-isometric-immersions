import HyperbolicPlane.VelocityGrowth
import HyperbolicPlane.ProjectorMargin
import HyperbolicPlane.ProfileInduction

/-! All normalized leading estimates of §3 given the bounds on the parallel frame. -/
noncomputable section
open scoped Matrix
namespace HyperbolicPlane.Profiles

theorem averagedProjector_eq_model (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (t : ℝ) :
    averagedProjector g t = modelMean g.seed.amplitude ((switching g.seed g.cell t,bias g t),g.speed*t) := by
  ext i j
  simp only [averagedProjector,modelMean,Qnormal_model hg]

/-- Inverting the angular average costs no power of cosh(t), in every derivative. -/
theorem inverse_mean_growth (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (hQ : ∀ i j, ProfileGrowth 0 (fun cell (p : Plane) => Qnormal (inCell g cell) p.1 p.2 i j)) (i j : Fin 2) :
    ProfileGrowth 0 (fun cell (p : Plane) => (averagedProjector (inCell g cell) p.1)⁻¹ i j) := by
  let M : Cell → Plane → Matrix (Fin 2) (Fin 2) ℝ := fun c p => averagedProjector (inCell g c) p.1
  obtain ⟨δ,hδ,hm⟩ := modelMean_margin g.seed.amplitude_gt
  apply ProfileGrowth.inv₂ (A := M) (fun i j => (hQ i j).mean) _ hδ _ i j
  · intro c p
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (mean_Qnormal_isUnit_all_switches (g := inCell g c) hg p.1))
  · intro c p hp
    rw [show M c p = _ from averagedProjector_eq_model (inCell g c) hg p.1]
    exact hm _ (switching_mem g.seed hp) _ (hg.2.2.2.2 p.1).2 _

theorem leadingGrowth_of_frame (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (hf : ∀ i, ProfileGrowth 0 (fun _ (p : Plane) => g.E p.1 i)) : LeadingGrowth g := by
  obtain ⟨hV,hR⟩ := leading_velocity_growth g hg hf
  have hQ := leading_projector_growth g hf hV hR
  exact ⟨hf,hV,hR,fun a b => (seed_gram_duals g.seed hg.2.1 a b).1,
    fun a b => (seed_gram_duals g.seed hg.2.1 a b).2,hQ,inverse_mean_growth g hg hQ⟩

end HyperbolicPlane.Profiles
