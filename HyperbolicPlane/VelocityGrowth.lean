import HyperbolicPlane.RadiusGrowth

/-! Compact angular parameters and all differentiated bounds for the leading velocity. -/
noncomputable section
open scoped ContDiff Matrix
namespace HyperbolicPlane.Profiles
open CollarRecursion

theorem reparametrized_growth {A : ℝ} (hA : 4*Real.pi < A) {s : Cell → Plane → ℝ} {e : Cell → Plane → V 2}
    (hs : ProfileGrowth 0 s) (he : ProfileGrowth 0 e)
    (hsPer : ∀ c t, Function.Periodic (fun u => s c (t,u)) (2*Real.pi))
    (hePer : ∀ c t, Function.Periodic (fun u => e c (t,u)) (2*Real.pi))
    (hd : ∀ c p, dot (e c p) (e c p) ≤ (1/4:ℝ)^2) :
    ProfileGrowth 0 (fun c p => reparametrized A (s c p) (e c p) p.2) := by
  let b := fun c (p : Plane) => ((s c p,e c p),p.2)
  have hb : BoundedJetsOn cellPeriod b := ((BoundedJetsOn.of_profile hs (fun _ _ hp => hp.1)).prodMk
    (BoundedJetsOn.of_profile he (fun _ _ hp => hp.1))).prodMk angle_bounded_on_period
  obtain ⟨B,hB⟩ := hb.jets []
  let K := Metric.closedBall (0 : (ℝ × V 2) × ℝ) B ∩ {q | dot q.1.2 q.1.2 ≤ (1/4:ℝ)^2}
  have hc : IsClosed {q : (ℝ × V 2) × ℝ | dot q.1.2 q.1.2 ≤ (1/4:ℝ)^2} := by
    apply isClosed_le _ continuous_const
    unfold dot
    fun_prop
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right hc
  have hm (c : Cell) (p : Plane) (hp : p ∈ cellPeriod c) : b c p ∈ K :=
    ⟨Metric.mem_closedBall.mpr (by simpa using hB c p hp),hd c p⟩
  apply profileGrowth_of_period (hb.compact_comp hK hm
    (fun q hq => reparametrized_param_smoothAt hA q hq.2) (fun c p => reparametrized_param_smoothAt hA _ (hd c p)))
  intro c t u
  change reparametrized A (s c (t,u+2*Real.pi)) (e c (t,u+2*Real.pi)) (u+2*Real.pi) = _
  have hs' : s c (t,u+2*Real.pi) = s c (t,u) := hsPer c t u
  have he' : e c (t,u+2*Real.pi) = e c (t,u) := hePer c t u
  rw [hs',he']
  exact reparametrized_periodic A _ _ u

theorem leading_velocity_growth (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (hf : ∀ i, ProfileGrowth 0 (fun _ (p : Plane) => g.E p.1 i)) :
    ProfileGrowth 1 (fun cell (p : Plane) => velocity (inCell g cell) p.1 p.2) ∧
    ProfileGrowth (-2) (fun _ (p : Plane) => ((radius g p.1)^2)⁻¹) := by
  obtain ⟨hR,hI⟩ := radius_weights g hg hf
  have hp := (ProfileGrowth.coord hf (ProfileGrowth.const (g.c • e₁))).lift hf
  have hη : ProfileGrowth 0 (fun _ (p : Plane) => bias g p.1) :=
    (hI.smul ((hp.coord hf).rotate (-g.speed))).mono (by decide)
  have hW := reparametrized_growth g.seed.amplitude_gt (switching_growth g.seed) hη
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ p => (hg.2.2.2.2 p.1).2)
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

end HyperbolicPlane.Profiles
