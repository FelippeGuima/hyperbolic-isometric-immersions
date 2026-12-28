import Manuscript.Join.Correction
import Manuscript.Join.Parameter

/-! The one-period interpolation of §10.1. The two parameters vary
independently near the diagonal. The correction is supported on the
closed middle half of the interval. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff Real
open HyperbolicSpace.Annulus HyperbolicSpace.Ribbon

namespace Manuscript
namespace Join

def cutoff (T u : ℝ) := Real.smoothTransition (3*u/T - 1)

theorem cutoff_smooth (T : ℝ) : ContDiff ℝ ∞ (cutoff T) :=
  Real.smoothTransition.contDiff.comp
    (f := fun u : ℝ => 3*u/T - 1) (by fun_prop)

def blend (δ T : ℝ) (q : Plane) : Surface := fun p =>
  (1-cutoff T p.1) • bent δ q.1 p + cutoff T p.1 • bent δ q.2 p

variable {δ T l v₀ : ℝ} {q : Plane}

theorem blend_diag (δ T l : ℝ) : blend δ T (l,l) = bent δ l := by
  funext p
  simp [blend,← add_smul]

theorem blend_left (hT : 0 < T) (p : Plane) (hp : p.1 ≤ T/4) :
    blend δ T q =ᶠ[𝓝 p] bent δ q.1 := by
  filter_upwards [continuousAt_fst.eventually
    (gt_mem_nhds (show p.1 < T/3 by linarith))] with y hy
  change y.1 < T/3 at hy
  have h0 : cutoff T y.1 = 0 :=
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hT).mpr (by linarith)))
  simp [blend,h0]

theorem blend_right (hT : 0 < T) (p : Plane) (hp : 3*T/4 ≤ p.1) :
    blend δ T q =ᶠ[𝓝 p] bent δ q.2 := by
  filter_upwards [continuousAt_fst.eventually
    (lt_mem_nhds (show 2*T/3 < p.1 by linarith))] with y hy
  change 2*T/3 < y.1 at hy
  have h1 : cutoff T y.1 = 1 := Real.smoothTransition.one_of_one_le
    (le_sub_iff_add_le.mpr ((le_div_iff₀ hT).mpr (by linarith)))
  simp [blend,h1]

theorem blend_smooth (T : ℝ) (h₁ : ContDiff ℝ ∞ (bent δ q.1))
    (h₂ : ContDiff ℝ ∞ (bent δ q.2)) : ContDiff ℝ ∞ (blend δ T q) := by
  have hs : ContDiff ℝ ∞ (fun p : Plane => cutoff T p.1) := (cutoff_smooth T).comp contDiff_fst
  exact ((contDiff_const.sub hs).smul h₁).add (hs.smul h₂)

theorem blend_periodic (T : ℝ) (h₁ : IsPeriodic (bent δ q.1))
    (h₂ : IsPeriodic (bent δ q.2)) : IsPeriodic (blend δ T q) := by
  intro u t
  simp only [blend,h₁ u t,h₂ u t]

theorem blend_equivariant (T : ℝ) (h₁ : IsEquivariant (bent δ q.1))
    (h₂ : IsEquivariant (bent δ q.2)) : IsEquivariant (blend δ T q) := by
  intro p i
  simp only [blend, Pi.add_apply, Pi.smul_apply, smul_eq_mul,h₁ p i,h₂ p i]
  change (1-cutoff T p.1) * _ + cutoff T p.1 * _ = _
  ring

theorem blend_family_at (T : ℝ) (hj : ∀ᶠ k in 𝓝 l, ∀ p, 0 < jac δ k p) (p : Plane) :
    ContDiffAt ℝ ∞ (Function.uncurry (blend δ T)) ((l,l),p) := by
  have hs : ContDiffAt ℝ ∞ (fun y : Plane × Plane => cutoff T y.2.1) ((l,l),p) :=
    (cutoff_smooth T).contDiffAt.comp _ (contDiffAt_fst.comp _ contDiffAt_snd)
  have h₁ : ContDiffAt ℝ ∞ (fun y : Plane × Plane => bent δ y.1.1 y.2) ((l,l),p) :=
    (bent_smooth_at hj p).comp ((l,l),p) (g := Function.uncurry (bent δ)) (f := fun y : Plane × Plane => (y.1.1,y.2))
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have h₂ : ContDiffAt ℝ ∞ (fun y : Plane × Plane => bent δ y.1.2 y.2) ((l,l),p) :=
    (bent_smooth_at hj p).comp ((l,l),p) (g := Function.uncurry (bent δ)) (f := fun y : Plane × Plane => (y.1.2,y.2))
      (contDiffAt_fst.snd.prodMk contDiffAt_snd)
  exact ((contDiffAt_const.sub hs).smul h₁).add (hs.smul h₂)

theorem blend_germs (T : ℝ) (hj : ∀ᶠ k in 𝓝 l, ∀ p, 0 < jac δ k p) :
    ∀ᶠ q : Plane in 𝓝 (l,l), ContDiff ℝ ∞ (blend δ T q) ∧ IsPeriodic (blend δ T q) := by
  filter_upwards [continuousAt_fst.eventually hj,continuousAt_snd.eventually hj] with q h₁ h₂
  exact ⟨blend_smooth T (bent_smooth h₁) (bent_smooth h₂),
    blend_periodic T (bent_periodic h₁) (bent_periodic h₂)⟩

theorem one_period (H : Relative.relativeAnnulus) (hw : validWidth v₀)
    (hδ : 0 < δ) (hd : δ < v₀) : localStep δ := by
  intro l hl
  let T := 2*π*δ
  have hT : 0 < T := by unfold T; positivity
  have hab : T/4 < 3*T/4 := by linarith
  have hZ := flatRibbons _ hw _ hδ hd _ hl
  obtain ⟨n,ε,hε,repair⟩ := repair_neighborhood H (by positivity : 0 < T/4) hab
    (by linarith : 3*T/4 < T) hZ
  have hj := jac_near hw hδ hd hl
  have hs := blend_germs T hj
  have hf := blend_family_at T hj
  have hJ := near_of_family hab n hε (blend δ T) hf hs
  have hD := near_of_family hab n hε (fun q => defect (blend δ T q))
    (fun p => defect_family_at _ (hf p)) (hs.mono fun _ h =>
      ⟨defect_smooth h.1,defect_periodic h.2⟩)
  have hi := immersion_of_family hab (blend δ T) hf hs (by
    rw [blend_diag]
    exact fun p => (reference_valid hZ p).1.injective)
  rw [blend_diag] at hJ
  simp only [blend_diag,defect_zero (fun p => (reference_valid hZ p).1)] at hD
  filter_upwards [hs,hi,hJ,hD] with q hq hI hJ' hD'
  intro h₁ h₂
  have hL := flatRibbons _ hw _ hδ hd _ h₁
  have hR := flatRibbons _ hw _ hδ hd _ h₂
  exact repair _ _ _ hL hR hq.1 hq.2 (blend_equivariant T hL.2.2.1 hR.2.2.1)
    (blend_left hT) (blend_right hT) hI hJ' hD'

end Join

/-- Lemma 10.1 reduced to precisely the reviewed relative annulus theorem of §8. -/
theorem flatJoin_of_relative (h : Relative.relativeAnnulus) : Lemma101 := by
  intro v₀ hw δ hδ hd
  exact Join.subdivide (Join.one_period h hw hδ hd) (flatRibbons v₀ hw δ hδ hd)

end Manuscript
