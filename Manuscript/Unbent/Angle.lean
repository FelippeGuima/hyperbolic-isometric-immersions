import HyperbolicSpace.Definitions
import Manuscript.Unbent.Frenet

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! The inverse angular change of variables for the unbent ribbon is only
needed on the open strip of admissible transverse coordinates. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff Real
open HyperbolicSpace.Annulus HyperbolicSpace.Ribbon
namespace Manuscript.Unbent

def den (l : ℝ) (p : Plane) := 1 + p.1 * deriv (pitch l) p.2

theorem angle_period (l v t : ℝ) :
    angle l (v,t + 2 * π) = angle l (v,t) + 2 * π := by
  simp only [angle,pitch_periodic l t]
  ring

theorem angle_neg (l v t : ℝ) : angle l (v,-t) = -angle l (v,t) := by
  simp only [angle,pitch_neg]
  ring

theorem angle_smooth (l : ℝ) : ContDiff ℝ ∞ (angle l) :=
  contDiff_snd.add (contDiff_fst.mul
    ((smooth_slice (f := pitch) contDiff_pitch l).comp contDiff_snd))

theorem angle_deriv (l : ℝ) (p : Plane) :
    da (angle l) p = den l p :=
  da_of_hasDerivAt (angle_smooth l)
    ((hasDerivAt_id' p.2).add ((hasDerivAt_pitch l p.2).const_mul p.1))

variable {v₀ l : ℝ} {p : Plane}
  (hw : validWidth v₀) (hl : l ∈ Icc (0 : ℝ) (π / 2))

include hw hl

theorem angle_bijective {v : ℝ} (hv : |v| < v₀) :
    Function.Bijective (fun s => angle l (v,s)) :=
  angularBijective l v (hw.2 l hl v hv)

theorem angle_strictMono {v : ℝ} (hv : |v| < v₀) :
    StrictMono (fun s => angle l (v,s)) :=
  strictMono_of_hasDerivAt_pos (fun s =>
    (hasDerivAt_id' s).add ((hasDerivAt_pitch l s).const_mul v)) (hw.2 l hl v hv)

theorem eta_shear (hp : |p.1| < v₀) : eta l (shear (angle l) p) = p.2 :=
  Function.leftInverse_invFun (angle_bijective hw hl hp).1 p.2

theorem angle_eta (hp : |p.1| < v₀) : angle l (p.1,eta l p) = p.2 :=
  Function.rightInverse_invFun (angle_bijective hw hl hp).2 p.2

theorem eta_period {v : ℝ} (hv : |v| < v₀) (t : ℝ) :
    eta l (v,t + 2 * π) = eta l (v,t) + 2 * π := by
  apply (angle_bijective hw hl hv).1
  calc
    _ = t + 2 * π := angle_eta hw hl (p := (v,t + 2 * π)) hv
    _ = angle l (v,eta l (v,t)) + 2 * π := congrArg (· + 2 * π) (angle_eta hw hl (p := (v,t)) hv).symm
    _ = _ := (angle_period l v _).symm

theorem eta_neg {v : ℝ} (hv : |v| < v₀) (t : ℝ) : eta l (v,-t) = -eta l (v,t) := by
  apply (angle_bijective hw hl hv).1
  calc
    _ = -t := angle_eta hw hl (p := (v,-t)) hv
    _ = -angle l (v,eta l (v,t)) := congrArg Neg.neg (angle_eta hw hl (p := (v,t)) hv).symm
    _ = _ := (angle_neg l v _).symm

theorem eta_smooth (hp : |p.1| < v₀) : ContDiffAt ℝ ∞ (eta l) p := by
  let q := (p.1,eta l p)
  let A := shear (angle l)
  have hA : A q = p := Prod.ext rfl (angle_eta hw hl hp)
  have hs : ContDiffAt ℝ ∞ A q := (contDiff_shear (angle_smooth l)).contDiffAt
  let L := (fderiv ℝ A q).toLinearMap
  have hi : Function.Injective L :=
    fderiv_shear_injective (angle_smooth l) (by rw [angle_deriv]; exact (hw.2 l hl _ hp _).ne')
  let e : Plane ≃L[ℝ] Plane :=
    (LinearEquiv.ofBijective L ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  have hd : HasFDerivAt A (e : Plane →L[ℝ] Plane) q :=
    (hs.differentiableAt (by simp)).hasFDerivAt
  have hn : 1 ≤ (∞ : WithTop ℕ∞) := by simp
  let G (x : Plane) := (x.1,eta l x)
  have he : ∀ᶠ x in 𝓝 q, G (A x) = x := by
    have h : ∀ᶠ x : Plane in 𝓝 q, |x.1| < v₀ :=
      continuous_fst.abs.continuousAt.eventually (gt_mem_nhds (show |q.1| < v₀ from hp))
    exact h.mono fun x hx => Prod.ext rfl (eta_shear hw hl hx)
  have hG : ContDiffAt ℝ ∞ G (A q) := (hs.to_localInverse hd hn).congr_of_eventuallyEq
    ((hs.hasStrictFDerivAt' hd hn).localInverse_unique (g := G) he)
  rw [hA] at hG
  exact hG.snd

theorem eta_velocity {v θ : ℝ → ℝ} {v' θ' t : ℝ}
    (hp : |v t| < v₀) (hv : HasDerivAt v v' t) (ht : HasDerivAt θ θ' t) :
    HasDerivAt (fun s => eta l (v s,θ s))
      ((θ' - v' * pitch l (eta l (v t,θ t))) / den l (v t,eta l (v t,θ t))) t := by
  let e := fun s => eta l (v s,θ s)
  have hs : DifferentiableAt ℝ (eta l) (v t,θ t) :=
    (eta_smooth hw hl (p := (v t,θ t)) hp).differentiableAt (by simp)
  have hd : DifferentiableAt ℝ e t :=
    DifferentiableAt.comp (g := eta l) (f := fun s => (v s,θ s)) t hs (hv.prodMk ht).differentiableAt
  have hc := hd.hasDerivAt.fun_add
    (hv.fun_mul ((hasDerivAt_pitch l (e t)).comp t hd.hasDerivAt))
  have hn : ∀ᶠ s in 𝓝 t, |v s| < v₀ := hv.continuousAt.abs.eventually (gt_mem_nhds hp)
  have he := ht.unique (hc.congr_of_eventuallyEq
    (hn.mono fun s hs => (angle_eta hw hl (p := (v s,θ s)) hs).symm))
  change HasDerivAt e ((θ' - v' * pitch l (e t)) / den l (v t,e t)) t
  have hd' : deriv e t = (θ' - v' * pitch l (e t)) / den l (v t,e t) := by
    apply (eq_div_iff (hw.2 l hl _ hp (e t)).ne').mpr
    simp only [Function.comp_apply] at he
    rw [he]
    ring
  rw [← hd']
  exact hd.hasDerivAt

end Manuscript.Unbent
