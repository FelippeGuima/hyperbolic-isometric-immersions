import Manuscript.Relative.Statement
import HyperbolicSpace.LinearSymmetry

/-! # The annular right inverse under local frame conditions

Compactness of one angular turn supplies an open neighborhood of every
regular parallel consisting of regular parallels. A smooth radial map into
this neighborhood lets us use the global angular integral results locally.
It fixes a smaller neighborhood, so the full derivatives agree at the ends.
-/

noncomputable section
open Set Filter Topology HyperbolicSpace.Annulus
open scoped ContDiff Matrix
namespace Manuscript.Relative

variable {J : Surface} {h k : HyperbolicSpace.Annulus.Tensor}
variable {a b u : ℝ} {p : Plane}

private def Good (J : Surface) (u : ℝ) : Prop :=
  ∀ θ, (frame J (u,θ)).det ≠ 0 ∧ denominator J (u,θ) ≠ 0

private theorem good_near (hJ : ContDiff ℝ ∞ J) (hp : IsPeriodic J)
    (hg : Good J u) : ∀ᶠ v in 𝓝 u, Good J v := by
  let s := {x : Plane | (frame J x).det ≠ 0 ∧ denominator J x ≠ 0}
  have hs : IsOpen s := by
    have hc : Continuous (frame J) := continuous_matrix fun i j =>
      continuous_iff_continuousAt.mpr fun _ =>
        (frame_smoothAt hJ.contDiffAt i j).continuousAt
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hd,hn⟩
    exact (hc.matrix_det.continuousAt.eventually_ne hd).and
      ((denominator_smoothAt hJ.contDiffAt hd).continuousAt.eventually_ne hn)
  have hsub : {u} ×ˢ Icc 0 (2*Real.pi) ⊆ s := by
    rintro ⟨v,t⟩ ⟨hv,_⟩
    change v = u at hv
    subst v
    exact hg t
  obtain ⟨U,V,hU,_,hu,hv,hsub'⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_Icc hs hsub
  filter_upwards [hU.mem_nhds (hu (mem_singleton u))] with v hw
  intro θ
  have per : Function.Periodic (fun t => (v,t) ∈ s) (2*Real.pi) := by
    intro t
    have h₁ : frame J (v,t+2*Real.pi) = frame J (v,t) := frame_periodic hp v t
    have h₂ : denominator J (v,t+2*Real.pi) = denominator J (v,t) := denominator_periodic hp v t
    simp only [s,mem_setOf_eq,h₁,h₂]
  obtain ⟨t,ht,he⟩ := per.exists_mem_Ico₀ (by positivity) θ
  exact Eq.mpr he (hsub' ⟨hw,hv (Ico_subset_Icc_self ht)⟩)

private def radialMap (σ : ℝ → ℝ) (p : Plane) : Plane := (σ p.1,p.2)

private theorem localize (hJ : ContDiff ℝ ∞ J) (hp : IsPeriodic J) (hg : Good J u) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ (radialMap σ) ∧ σ =ᶠ[𝓝 u] id ∧ ∀ v, Good J (σ v) := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (good_near hJ hp hg)
  let χ : ContDiffBump u := ⟨r/2,r,by linarith,by linarith⟩
  let σ := fun v => u + χ v * (v-u)
  have hd : ContDiff ℝ ∞ σ :=
    contDiff_const.add (χ.contDiff.mul (contDiff_id.sub contDiff_const))
  refine ⟨σ,(hd.comp contDiff_fst).prodMk contDiff_snd,?_,fun v => hs ?_⟩
  · filter_upwards [χ.eventuallyEq_one] with v hv
    change χ v = 1 at hv
    simp [σ,hv]
  · rw [Metric.mem_ball, Real.dist_eq]
    change |u + χ v * (v-u) - u| < r
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg χ.nonneg]
    by_cases hv : dist v u < r
    · exact (mul_le_of_le_one_left (abs_nonneg _) χ.le_one).trans_lt
        (by rwa [Real.dist_eq] at hv)
    · rw [χ.zero_of_le_dist (le_of_not_gt hv),zero_mul]
      exact hr

private theorem radial_eq {σ : ℝ → ℝ} (he : σ =ᶠ[𝓝 p.1] id) (f : Plane → ℝ) :
    f ∘ radialMap σ =ᶠ[𝓝 p] f := by
  filter_upwards [he.comp_tendsto (continuous_fst.tendsto p)] with y hy
  change σ y.1 = y.1 at hy
  simp only [Function.comp_apply, radialMap, hy]

private theorem weight_odd (hJ : ContDiff ℝ ∞ J) (he : IsEquivariant J)
    (hd : (frame J p).det ≠ 0) :
    scalarWeight J (reflect p) = -1 * scalarWeight J p := by
  change scalarWeight J (HyperbolicSpace.Annulus.reflect p) = _
  simp [scalarWeight,coefficient_reflect hJ he hd,reflectionSign]

private theorem denom_even (hJ : ContDiff ℝ ∞ J) (he : IsEquivariant J)
    (hd : (frame J p).det ≠ 0) : denominator J (reflect p) = denominator J p := by
  change denominator J (HyperbolicSpace.Annulus.reflect p) = _
  simp [denominator,coefficient_reflect hJ he hd,reflectionSign]

private theorem weight_smooth_radial {σ : ℝ → ℝ} (hJ : ContDiff ℝ ∞ J)
    (hs : ContDiff ℝ ∞ (radialMap σ)) (hg : ∀ v, Good J (σ v)) :
    ContDiff ℝ ∞ (scalarWeight J ∘ radialMap σ) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    (scalarWeight_smoothAt hJ.contDiffAt (hg x.1 x.2).1).comp x hs.contDiffAt

private theorem q_odd (hJ : ContDiff ℝ ∞ J) (hp : IsPeriodic J)
    (he : IsEquivariant J) (hg : Good J u) :
    Function.Odd (fun θ => scalarQ J (u,θ)) := by
  intro θ
  let x := (u,θ)
  change scalarQ J (HyperbolicSpace.Annulus.reflect x) = -scalarQ J x
  obtain ⟨σ,hs,heq,hs'⟩ := localize hJ hp hg
  have hw := weight_smooth_radial hJ hs hs'
  have ho (y : Plane) : (scalarWeight J ∘ radialMap σ) (HyperbolicSpace.Annulus.reflect y) =
      -1 * (scalarWeight J ∘ radialMap σ) y := weight_odd hJ he (hs' y.1 y.2).1
  have hu := du_reflect hw ho x
  have ha := da_reflect hw ho x
  unfold du at hu
  unfold da at ha
  rw [(radial_eq (p := HyperbolicSpace.Annulus.reflect x) heq _).fderiv_eq,
    (radial_eq (p := x) heq _).fderiv_eq] at hu ha
  have hd : (frame J x).det ≠ 0 := (hg θ).1
  have hw' : scalarWeight J (HyperbolicSpace.Annulus.reflect x) = -1 * scalarWeight J x :=
    weight_odd hJ he hd
  have hn : denominator J (HyperbolicSpace.Annulus.reflect x) = denominator J x :=
    denom_even hJ he hd
  simp only [scalarQ,du,da,hu,ha,hw',hn,coefficient_reflect hJ he hd]
  simp [reflectionSign, show (3:Fin 4) ≠ 1 by decide]
  ring

private theorem f_odd (hJ : ContDiff ℝ ∞ J) (he : IsEquivariant J)
    (hi : IsInvariant h) (hg : Good J u) :
    Function.Odd (fun θ => scalarF J h (u,θ)) := by
  intro θ
  let x := (u,θ)
  change scalarF J h (HyperbolicSpace.Annulus.reflect x) = -scalarF J h x
  have hd : (frame J x).det ≠ 0 := (hg θ).1
  have hn : denominator J (HyperbolicSpace.Annulus.reflect x) = denominator J x :=
    denom_even hJ he hd
  simp only [scalarF, hi x, hn, coefficient_reflect hJ he hd]
  simp [reflectionSign, show (2:Fin 4) ≠ 1 by decide, show (3:Fin 4) ≠ 1 by decide,
    show (2:Fin 3) ≠ 1 by decide]
  ring

theorem scalarQ_odd_on (hJ : ContDiff ℝ ∞ J) (hp : IsPeriodic J)
    (he : IsEquivariant J)
    (hg : ∀ x ∈ strip a b, (frame J x).det ≠ 0 ∧ denominator J x ≠ 0) (hu : u ∈ Icc a b) :
    Function.Odd (fun θ => scalarQ J (u,θ)) :=
  q_odd hJ hp he fun θ => hg (u,θ) hu

theorem scalarF_odd_on (hJ : ContDiff ℝ ∞ J) (he : IsEquivariant J)
    (hi : IsInvariant h)
    (hg : ∀ x ∈ strip a b, (frame J x).det ≠ 0 ∧ denominator J x ≠ 0) (hu : u ∈ Icc a b) :
    Function.Odd (fun θ => scalarF J h (u,θ)) :=
  f_odd hJ he hi fun θ => hg (u,θ) hu

private theorem radial_smooth {σ : ℝ → ℝ} (hJ : ContDiff ℝ ∞ J)
    (hh : ∀ i, ContDiff ℝ ∞ (h i)) (hs : ContDiff ℝ ∞ (radialMap σ))
    (hg : ∀ v, Good J (σ v)) :
    ContDiff ℝ ∞ (scalarQ J ∘ radialMap σ) ∧
    ContDiff ℝ ∞ (scalarF J h ∘ radialMap σ) :=
  ⟨contDiff_iff_contDiffAt.mpr fun x =>
    (scalarQ_smoothAt hJ.contDiffAt (hg x.1 x.2).1 (hg x.1 x.2).2).comp x hs.contDiffAt,
   contDiff_iff_contDiffAt.mpr fun x =>
    (scalarF_smoothAt hJ.contDiffAt (fun i => (hh i).contDiffAt)
      (hg x.1 x.2).1 (hg x.1 x.2).2).comp x hs.contDiffAt⟩

private theorem v_even {σ : ℝ → ℝ} (hJ : ContDiff ℝ ∞ J)
    (hp : IsPeriodic J) (he : IsEquivariant J) (hi : IsInvariant h)
    (hg : ∀ v, Good J (σ v)) (u : ℝ) :
    Function.Even (fun θ => scalarV J h (σ u,θ)) :=
  angularSolve_even (q := scalarQ J ∘ radialMap σ) (f := scalarF J h ∘ radialMap σ)
    (fun v => q_odd hJ hp he (hg v)) (fun v => f_odd hJ he hi (hg v)) u

theorem scalarV_even_on (hJ : ContDiff ℝ ∞ J) (hp : IsPeriodic J)
    (he : IsEquivariant J) (hi : IsInvariant h)
    (hg : ∀ x ∈ strip a b, (frame J x).det ≠ 0 ∧ denominator J x ≠ 0) (hu : u ∈ Icc a b) :
    Function.Even (fun θ => scalarV J h (u,θ)) :=
  v_even (σ := fun _ => u) hJ hp he hi (fun _ θ => hg (u,θ) hu) u

private theorem radial_solve (σ : ℝ → ℝ) (q f : Plane → ℝ) :
    angularSolve q f ∘ radialMap σ = angularSolve (q ∘ radialMap σ) (f ∘ radialMap σ) := rfl

theorem scalarV_smoothAt_on (hJ : ContDiff ℝ ∞ J) (hp : IsPeriodic J)
    (hh : ∀ i, ContDiff ℝ ∞ (h i))
    (hg : ∀ x ∈ strip a b, (frame J x).det ≠ 0 ∧ denominator J x ≠ 0) (hx : p ∈ strip a b) :
    ContDiffAt ℝ ∞ (scalarV J h) p := by
  obtain ⟨σ,hs,heq,hs'⟩ := localize hJ hp (u := p.1) fun θ => hg (p.1,θ) hx
  obtain ⟨hq,hf⟩ := radial_smooth hJ hh hs hs'
  have hv : ContDiff ℝ ∞ (scalarV J h ∘ radialMap σ) := by
    rw [scalarV,radial_solve]
    exact angularSolve_smooth hq hf
  exact hv.contDiffAt.congr_of_eventuallyEq (radial_eq heq _).symm

theorem scalarV_equation_on (hJ : ContDiff ℝ ∞ J) (hp : IsPeriodic J)
    (hh : ∀ i, ContDiff ℝ ∞ (h i))
    (hg : ∀ x ∈ strip a b, (frame J x).det ≠ 0 ∧ denominator J x ≠ 0) (hx : p ∈ strip a b) :
    da (scalarV J h) p + scalarQ J p * scalarV J h p = scalarF J h p := by
  obtain ⟨σ,hs,heq,hs'⟩ := localize hJ hp (u := p.1) fun θ => hg (p.1,θ) hx
  obtain ⟨hq,hf⟩ := radial_smooth hJ hh hs hs'
  have hv := radial_eq (p := p) heq (scalarV J h)
  have he : fderiv ℝ (scalarV J h ∘ radialMap σ) p (0,1) +
      (scalarQ J ∘ radialMap σ) p * (scalarV J h ∘ radialMap σ) p =
      (scalarF J h ∘ radialMap σ) p := angularSolve_eq hq hf p
  rwa [hv.fderiv_eq,hv.eq_of_nhds,(radial_eq (p := p) heq (scalarQ J)).eq_of_nhds,
    (radial_eq (p := p) heq (scalarF J h)).eq_of_nhds] at he

theorem metricVariation_linearInverse_on (hJ : ContDiff ℝ ∞ J) (hp : IsPeriodic J)
    (hh : ∀ i, ContDiff ℝ ∞ (h i))
    (hg : ∀ x ∈ strip a b, (frame J x).det ≠ 0 ∧ denominator J x ≠ 0) (hx : p ∈ strip a b)
    (i : Fin 3) : metricVariation J (linearInverse J h) i p = h i p :=
  metricVariation_linearInverse_at hJ.contDiffAt (fun j => (hh j).contDiffAt)
    (hg p hx).1 (hg p hx).2 (scalarV_smoothAt_on hJ hp hh hg hx)
    (scalarV_equation_on hJ hp hh hg hx) i

private theorem data_reflect (hJ : ContDiff ℝ ∞ J) (hp : IsPeriodic J)
    (hh : ∀ i, ContDiff ℝ ∞ (h i)) (he : IsEquivariant J) (hi : IsInvariant h)
    (hg : ∀ x ∈ strip a b, (frame J x).det ≠ 0 ∧ denominator J x ≠ 0) (hx : p ∈ strip a b)
    (i : Fin 4) : frameData J h (HyperbolicSpace.Annulus.reflect p) i =
      reflectionSign i * frameData J h p i := by
  obtain ⟨σ,hs,heq,hs'⟩ := localize hJ hp (u := p.1) fun θ => hg (p.1,θ) hx
  obtain ⟨hq,hf⟩ := radial_smooth hJ hh hs hs'
  have hv : ContDiff ℝ ∞ (scalarV J h ∘ radialMap σ) := by
    rw [scalarV,radial_solve]
    exact angularSolve_smooth hq hf
  have ev (x : Plane) : (scalarV J h ∘ radialMap σ) (HyperbolicSpace.Annulus.reflect x) =
      1 * (scalarV J h ∘ radialMap σ) x := by
    rw [one_mul]
    exact v_even hJ hp he hi hs' x.1 x.2
  have eo (x : Plane) : ((scalarWeight J * scalarV J h) ∘ radialMap σ)
      (HyperbolicSpace.Annulus.reflect x) =
      -1 * ((scalarWeight J * scalarV J h) ∘ radialMap σ) x := by
    change scalarWeight J (reflect (σ x.1,x.2)) * (scalarV J h ∘ radialMap σ)
      (HyperbolicSpace.Annulus.reflect x) =
      -1 * (scalarWeight J (σ x.1,x.2) * (scalarV J h ∘ radialMap σ) x)
    rw [ev, weight_odd hJ he (hs' x.1 x.2).1]
    ring
  have hwv : ContDiff ℝ ∞ ((scalarWeight J * scalarV J h) ∘ radialMap σ) :=
    (weight_smooth_radial hJ hs hs').mul hv
  have hu := du_reflect hv ev p
  have ha := da_reflect hwv eo p
  unfold du at hu
  unfold da at ha
  rw [(radial_eq (p := HyperbolicSpace.Annulus.reflect p) heq _).fderiv_eq,
    (radial_eq (p := p) heq _).fderiv_eq] at hu ha
  have evp : scalarV J h (HyperbolicSpace.Annulus.reflect p) = scalarV J h p :=
    scalarV_even_on hJ hp he hi hg (u := p.1) hx p.2
  have ewp : scalarWeight J (HyperbolicSpace.Annulus.reflect p) = -1 * scalarWeight J p :=
    weight_odd hJ he (hg p hx).1
  fin_cases i
  · exact evp.trans (one_mul _).symm
  · change scalarWeight J (HyperbolicSpace.Annulus.reflect p) *
      scalarV J h (HyperbolicSpace.Annulus.reflect p) = -1 * (scalarWeight J p * scalarV J h p)
    rw [evp,ewp,mul_assoc]
  · change du (scalarV J h) (HyperbolicSpace.Annulus.reflect p) -
      h 0 (HyperbolicSpace.Annulus.reflect p) / 2 = 1 * (du (scalarV J h) p - h 0 p / 2)
    simp [du,hu,hi p]
  · change da (scalarWeight J * scalarV J h) (HyperbolicSpace.Annulus.reflect p) -
      h 2 (HyperbolicSpace.Annulus.reflect p) / 2 =
      1 * (da (scalarWeight J * scalarV J h) p - h 2 p / 2)
    simp [da,ha,hi p, show (2:Fin 3) ≠ 1 by decide]

theorem linearInverse_equivariant_on (hJ : ContDiff ℝ ∞ J) (hp : IsPeriodic J)
    (hh : ∀ i, ContDiff ℝ ∞ (h i)) (he : IsEquivariant J) (hi : IsInvariant h)
    (hg : ∀ x ∈ strip a b, (frame J x).det ≠ 0 ∧ denominator J x ≠ 0) (hx : p ∈ strip a b)
    (i : Fin 4) : linearInverse J h (reflect p) i = reflectionSign i * linearInverse J h p i := by
  change linearInverse J h (HyperbolicSpace.Annulus.reflect p) i = _
  simp only [linearInverse, Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [inv_frame_reflect hJ he (hg p hx).1, data_reflect hJ hp hh he hi hg hx]
  linear_combination reflectionSign i * (frame J p)⁻¹ i j * frameData J h p j *
    (reflectionSign_sq j)

private theorem v_periodic {σ : ℝ → ℝ} (hJ : ContDiff ℝ ∞ J) (hp : IsPeriodic J)
    (hh : ∀ i, ContDiff ℝ ∞ (h i)) (he : IsEquivariant J) (hi : IsInvariant h)
    (hph : ∀ i, IsPeriodic (h i))
    (hs : ContDiff ℝ ∞ (radialMap σ)) (hg : ∀ v, Good J (σ v)) :
    IsPeriodic (scalarV J h ∘ radialMap σ) := by
  obtain ⟨hq,hf⟩ := radial_smooth hJ hh hs hg
  rw [scalarV,radial_solve]
  exact angularSolve_periodic hq hf.continuous (fun v => q_odd hJ hp he (hg v))
    (fun v => f_odd hJ he hi (hg v)) (fun v => scalarQ_periodic hp (σ v))
    (fun v => scalarF_periodic hp hph (σ v))

theorem scalarV_periodic_on (hJ : ContDiff ℝ ∞ J) (hp : IsPeriodic J)
    (hh : ∀ i, ContDiff ℝ ∞ (h i)) (he : IsEquivariant J) (hi : IsInvariant h)
    (hph : ∀ i, IsPeriodic (h i))
    (hg : ∀ x ∈ strip a b, (frame J x).det ≠ 0 ∧ denominator J x ≠ 0) (hu : u ∈ Icc a b) :
    Function.Periodic (fun θ => scalarV J h (u,θ)) (2*Real.pi) := by
  obtain ⟨σ,hs,heq,hs'⟩ := localize hJ hp (u := u) fun θ => hg (u,θ) hu
  have hper : Function.Periodic (fun θ => scalarV J h (σ u,θ)) (2*Real.pi) :=
    v_periodic hJ hp hh he hi hph hs hs' u
  rwa [show σ u = u from heq.eq_of_nhds] at hper

theorem linearInverse_periodic_on (hJ : ContDiff ℝ ∞ J) (hp : IsPeriodic J)
    (hh : ∀ i, ContDiff ℝ ∞ (h i)) (he : IsEquivariant J) (hi : IsInvariant h)
    (hph : ∀ i, IsPeriodic (h i))
    (hg : ∀ x ∈ strip a b, (frame J x).det ≠ 0 ∧ denominator J x ≠ 0) (hu : u ∈ Icc a b) :
    Function.Periodic (fun θ => linearInverse J h (u,θ)) (2*Real.pi) := by
  intro θ
  let x := (u,θ)
  obtain ⟨σ,hs,heq,hs'⟩ := localize hJ hp (u := u) fun t => hg (u,t) hu
  have hv := v_periodic hJ hp hh he hi hph hs hs'
  have hw := scalarWeight_periodic hp
  have hwv : IsPeriodic ((scalarWeight J * scalarV J h) ∘ radialMap σ) :=
    fun v => (hw (σ v)).mul (hv v)
  have hv' : scalarV J h (turn x) = scalarV J h x :=
    scalarV_periodic_on hJ hp hh he hi hph hg hu θ
  have hd := hv.deriv_eq x
  have ha := hwv.deriv_eq x
  rw [(radial_eq (p := turn x) heq _).fderiv_eq, (radial_eq (p := x) heq _).fderiv_eq] at hd ha
  change linearInverse J h (turn x) = linearInverse J h x
  simp only [linearInverse,frameData,(frame_periodic hp).turn_eq,hv',hw.turn_eq,du,da,
    hd,ha,(hph _).turn_eq]

private theorem solve_linear {q f g : Plane → ℝ} (hq : ContDiff ℝ ∞ q)
    (hf : Continuous f) (hg : Continuous g) (t : ℝ) :
    angularSolve q (t • f + g) = t • angularSolve q f + angularSolve q g := by
  funext x
  let w := fun y => Real.exp (angularPrimitive q y)
  have hw : Continuous w := (angularPrimitive_smooth hq).exp.continuous
  have h₁ : Continuous (fun s => t • (w (x.1,s) * f (x.1,s))) :=
    ((hw.mul hf).comp (continuous_const.prodMk continuous_id)).const_smul t
  have h₂ : Continuous (fun s => w (x.1,s) * g (x.1,s)) :=
    (hw.mul hg).comp (continuous_const.prodMk continuous_id)
  have hx (y : Plane) : w y * (t • f + g) y = t • (w y * f y) + w y * g y := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  change Real.exp (-angularPrimitive q x) *
      (∫ s in (0:ℝ)..x.2, w (x.1,s) * (t • f + g) (x.1,s)) = _
  simp only [hx]
  rw [intervalIntegral.integral_add (h₁.intervalIntegrable ..) (h₂.intervalIntegrable ..),
    intervalIntegral.integral_smul]
  simp only [Pi.add_apply,Pi.smul_apply,angularSolve,angularPrimitive,w,smul_eq_mul]
  ring

private theorem v_linear_at (hJ : ContDiff ℝ ∞ J) (hp : IsPeriodic J)
    (hh : ∀ i, ContDiff ℝ ∞ (h i)) (hk : ∀ i, ContDiff ℝ ∞ (k i))
    (hg : ∀ x ∈ strip a b, (frame J x).det ≠ 0 ∧ denominator J x ≠ 0)
    (hx : p ∈ strip a b) (t : ℝ) :
    scalarV J (t • h + k) =ᶠ[𝓝 p] t • scalarV J h + scalarV J k := by
  obtain ⟨σ,hs,heq,hs'⟩ := localize hJ hp (u := p.1) fun θ => hg (p.1,θ) hx
  obtain ⟨hq,hf⟩ := radial_smooth hJ hh hs hs'
  have hf' := (radial_smooth hJ hk hs hs').2
  have he : scalarF J (t • h + k) ∘ radialMap σ =
      t • (scalarF J h ∘ radialMap σ) + scalarF J k ∘ radialMap σ := by
    funext y
    simp only [scalarF,Function.comp_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hv : scalarV J (t • h + k) ∘ radialMap σ =
      (t • scalarV J h + scalarV J k) ∘ radialMap σ := by
    change scalarV J (t • h + k) ∘ radialMap σ =
      t • (scalarV J h ∘ radialMap σ) + scalarV J k ∘ radialMap σ
    simp only [scalarV,radial_solve,he]
    exact solve_linear hq hf.continuous hf'.continuous t
  exact (radial_eq (p := p) heq _).symm.trans (hv ▸ radial_eq (p := p) heq _)

private theorem directional_linear {f f₁ f₂ : Plane → ℝ} {t : ℝ}
    (h₁ : DifferentiableAt ℝ f₁ p) (h₂ : DifferentiableAt ℝ f₂ p)
    (he : f =ᶠ[𝓝 p] t • f₁ + f₂) (v : Plane) :
    fderiv ℝ f p v = t * fderiv ℝ f₁ p v + fderiv ℝ f₂ p v := by
  rw [he.fderiv_eq,fderiv_add (h₁.const_smul t) h₂,fderiv_const_smul h₁]
  rfl

theorem linearInverse_linear_on (hJ : ContDiff ℝ ∞ J) (hp : IsPeriodic J)
    (hh : ∀ i, ContDiff ℝ ∞ (h i)) (hk : ∀ i, ContDiff ℝ ∞ (k i))
    (hg : ∀ x ∈ strip a b, (frame J x).det ≠ 0 ∧ denominator J x ≠ 0)
    (hx : p ∈ strip a b) (t : ℝ) :
    linearInverse J (t • h + k) p = t • linearInverse J h p + linearInverse J k p := by
  have dh := (scalarV_smoothAt_on hJ hp hh hg hx).differentiableAt (by simp)
  have dk := (scalarV_smoothAt_on hJ hp hk hg hx).differentiableAt (by simp)
  have dw := (scalarWeight_smoothAt hJ.contDiffAt (hg p hx).1).differentiableAt (by simp)
  have hv := v_linear_at hJ hp hh hk hg hx t
  have hw : scalarWeight J * scalarV J (t • h + k) =ᶠ[𝓝 p]
      t • (scalarWeight J * scalarV J h) + scalarWeight J * scalarV J k := by
    filter_upwards [hv] with x hx'
    rw [Pi.mul_apply,hx']
    simp only [Pi.smul_apply,Pi.add_apply,Pi.mul_apply,smul_eq_mul]
    ring
  have hd : du (scalarV J (t • h + k)) p =
      t * du (scalarV J h) p + du (scalarV J k) p :=
    directional_linear dh dk hv (1,0)
  have ha : da (scalarWeight J * scalarV J (t • h + k)) p =
      t * da (scalarWeight J * scalarV J h) p + da (scalarWeight J * scalarV J k) p :=
    directional_linear (dw.mul dh) (dw.mul dk) hw (0,1)
  have he : frameData J (t • h + k) p = t • frameData J h p + frameData J k p := by
    funext i
    fin_cases i
    · exact hv.eq_of_nhds
    · exact hw.eq_of_nhds
    · change du (scalarV J (t • h + k)) p - (t * h 0 p + k 0 p) / 2 =
        t * (du (scalarV J h) p - h 0 p / 2) + (du (scalarV J k) p - k 0 p / 2)
      rw [hd]
      ring
    · change da (scalarWeight J * scalarV J (t • h + k)) p - (t * h 2 p + k 2 p) / 2 =
        t * (da (scalarWeight J * scalarV J h) p - h 2 p / 2) +
        (da (scalarWeight J * scalarV J k) p - k 2 p / 2)
      rw [ha]
      ring
  simp only [linearInverse,he,Matrix.mulVec_add,Matrix.mulVec_smul]

end Manuscript.Relative
