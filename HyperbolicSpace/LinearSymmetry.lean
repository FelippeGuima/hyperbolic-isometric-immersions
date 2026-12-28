import HyperbolicSpace.Definitions
import HyperbolicSpace.LinearInverse

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-!
# Symmetry and radial support of the annular inverse

The lifted solution descends to the angular circle. Reflection of the
ambient coordinates changes the sign of the second coordinate only,
and reflection of a symmetric tensor changes the sign of the mixed entry.
-/

noncomputable section
open scoped ContDiff Matrix
open Filter
namespace HyperbolicSpace.Annulus

variable {J : Surface} {h : Tensor}

section Reflection

theorem reflectionSign_sq (i : Fin 4) : reflectionSign i * reflectionSign i = 1 := by
  unfold reflectionSign
  split <;> norm_num

theorem du_reflect {f : Plane → ℝ} {s : ℝ} (hf : ContDiff ℝ ∞ f)
    (he : ∀ p, f (reflect p) = s * f p) (p : Plane) :
    du f (reflect p) = s * du f p := by
  have d (x : Plane) : HasDerivAt (fun t => f (t,x.2)) (du f x) x.1 :=
    (hf.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt _
      ((hasDerivAt_id' x.1).prodMk (hasDerivAt_const x.1 x.2))
  have he' : (fun t => f (t,(reflect p).2)) = (fun t => s * f (t,p.2)) :=
    funext fun t => he (t,p.2)
  have dh := d (reflect p)
  rw [he'] at dh
  exact dh.unique ((d p).const_mul s)

theorem da_reflect {f : Plane → ℝ} {s : ℝ} (hf : ContDiff ℝ ∞ f)
    (he : ∀ p, f (reflect p) = s * f p) (p : Plane) :
    da f (reflect p) = -s * da f p := by
  have d (x : Plane) : HasDerivAt (fun t => f (x.1,t)) (da f x) x.2 :=
    (hf.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt _
      ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2))
  have he' : (fun t => f ((reflect p).1,t)) ∘ Neg.neg = (fun t => s * f (p.1,t)) :=
    funext fun t => he (p.1,t)
  have dh := (d (reflect p)).comp p.2 (hasDerivAt_neg p.2)
  change HasDerivAt ((fun t => f ((reflect p).1,t)) ∘ Neg.neg)
    (da f (reflect p) * -1) p.2 at dh
  rw [he'] at dh
  linarith only [dh.unique ((d p).const_mul s)]

theorem du_apply (hJ : ContDiff ℝ ∞ J) (p : Plane) (i : Fin 4) :
    du J p i = du (fun x => J x i) p := by
  have hd : ∀ j, DifferentiableAt ℝ (fun x => J x j) p :=
    differentiableAt_pi.mp (hJ.differentiable (by simp) p)
  unfold du
  rw [show fderiv ℝ J p = _ from fderiv_pi hd]
  rfl

theorem da_apply (hJ : ContDiff ℝ ∞ J) (p : Plane) (i : Fin 4) :
    da J p i = da (fun x => J x i) p := by
  have hd : ∀ j, DifferentiableAt ℝ (fun x => J x j) p :=
    differentiableAt_pi.mp (hJ.differentiable (by simp) p)
  unfold da
  rw [show fderiv ℝ J p = _ from fderiv_pi hd]
  rfl

theorem du_reflect_apply {s : ℝ} {i : Fin 4} (hJ : ContDiff ℝ ∞ J)
    (he : ∀ p, J (reflect p) i = s * J p i) (p : Plane) :
    du J (reflect p) i = s * du J p i := by
  rw [du_apply hJ, du_apply hJ]
  exact du_reflect (contDiff_pi.mp hJ i) he p

theorem da_reflect_apply {s : ℝ} {i : Fin 4} (hJ : ContDiff ℝ ∞ J)
    (he : ∀ p, J (reflect p) i = s * J p i) (p : Plane) :
    da J (reflect p) i = -s * da J p i := by
  rw [da_apply hJ, da_apply hJ]
  exact da_reflect (contDiff_pi.mp hJ i) he p

theorem frame_reflect (hJ : ContDiff ℝ ∞ J) (he : IsEquivariant J)
    (p : Plane) (i j : Fin 4) :
    frame J (reflect p) i j = reflectionSign i * frame J p i j * reflectionSign j := by
  have hu := du_reflect_apply hJ (fun x => he x j)
  have ha := da_reflect_apply hJ (fun x => he x j)
  fin_cases i
  · change du J (reflect p) j = 1 * du J p j * reflectionSign j
    rw [hu]; ring
  · change da J (reflect p) j = -1 * da J p j * reflectionSign j
    rw [ha]; ring
  · change du (du J) (reflect p) j = 1 * du (du J) p j * reflectionSign j
    rw [du_reflect_apply (du_smooth hJ) hu]; ring
  · change da (da J) (reflect p) j = 1 * da (da J) p j * reflectionSign j
    rw [da_reflect_apply (da_smooth hJ) ha]; ring

theorem inv_frame_reflect (hJ : ContDiff ℝ ∞ J) (he : IsEquivariant J)
    {p : Plane} (hdet : (frame J p).det ≠ 0) (i j : Fin 4) :
    (frame J (reflect p))⁻¹ i j = reflectionSign i * (frame J p)⁻¹ i j * reflectionSign j := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun k l =>
    reflectionSign k * (frame J p)⁻¹ k l * reflectionSign l
  have hmul : frame J (reflect p) * A = 1 := by
    ext k l
    calc
      _ = reflectionSign k * (frame J p * (frame J p)⁻¹) k l * reflectionSign l := by
        rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro r _
        dsimp only [A, Matrix.of_apply]
        rw [frame_reflect hJ he]
        linear_combination reflectionSign k * frame J p k r * (frame J p)⁻¹ r l *
          reflectionSign l * (reflectionSign_sq r)
      _ = _ := by
        rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_apply]
        split
        · subst l; simp [reflectionSign_sq]
        · simp
  rw [Matrix.inv_eq_right_inv hmul]
  rfl

theorem coefficient_reflect (hJ : ContDiff ℝ ∞ J) (he : IsEquivariant J)
    {p : Plane} (hdet : (frame J p).det ≠ 0) (i : Fin 4) :
    coefficient J i (reflect p) = -reflectionSign i * coefficient J i p := by
  simp only [coefficient, Matrix.vecMul, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [du_reflect_apply (da_smooth hJ) (da_reflect_apply hJ (fun x => he x j)),
      inv_frame_reflect hJ he hdet]
  linear_combination -(reflectionSign i * du (da J) p j * (frame J p)⁻¹ j i) *
    (reflectionSign_sq j)

theorem scalarWeight_reflect (hJ : ContDiff ℝ ∞ J) (he : IsEquivariant J)
    (hdet : ∀ x, (frame J x).det ≠ 0) (p : Plane) :
    scalarWeight J (reflect p) = -1 * scalarWeight J p := by
  simp [scalarWeight, coefficient_reflect hJ he (hdet p), reflectionSign]

theorem denominator_reflect (hJ : ContDiff ℝ ∞ J) (he : IsEquivariant J)
    (hdet : ∀ x, (frame J x).det ≠ 0) (p : Plane) :
    denominator J (reflect p) = denominator J p := by
  simp [denominator, coefficient_reflect hJ he (hdet p), reflectionSign]

theorem scalarWeight_smooth (hJ : ContDiff ℝ ∞ J) (hdet : ∀ x, (frame J x).det ≠ 0) :
    ContDiff ℝ ∞ (scalarWeight J) :=
  contDiff_iff_contDiffAt.mpr fun p => scalarWeight_smoothAt hJ.contDiffAt (hdet p)

theorem scalarQ_odd (hJ : ContDiff ℝ ∞ J) (he : IsEquivariant J)
    (hdet : ∀ x, (frame J x).det ≠ 0) (u : ℝ) :
    Function.Odd (fun θ => scalarQ J (u,θ)) := by
  intro θ
  let p := (u,θ)
  change scalarQ J (reflect p) = -scalarQ J p
  have hs := scalarWeight_smooth hJ hdet
  have hw := scalarWeight_reflect hJ he hdet
  simp only [scalarQ, du_reflect hs hw, da_reflect hs hw, hw, denominator_reflect hJ he hdet,
    coefficient_reflect hJ he (hdet p)]
  simp [reflectionSign, show (3:Fin 4) ≠ 1 by decide]
  ring

theorem scalarF_odd (hJ : ContDiff ℝ ∞ J) (he : IsEquivariant J)
    (hi : IsInvariant h) (hdet : ∀ x, (frame J x).det ≠ 0) (u : ℝ) :
    Function.Odd (fun θ => scalarF J h (u,θ)) := by
  intro θ
  let p := (u,θ)
  change scalarF J h (reflect p) = -scalarF J h p
  simp only [scalarF, hi p, denominator_reflect hJ he hdet, coefficient_reflect hJ he (hdet p)]
  simp [reflectionSign, show (2:Fin 4) ≠ 1 by decide, show (3:Fin 4) ≠ 1 by decide,
    show (2:Fin 3) ≠ 1 by decide]
  ring

theorem scalarV_even (hJ : ContDiff ℝ ∞ J) (he : IsEquivariant J)
    (hi : IsInvariant h) (hdet : ∀ x, (frame J x).det ≠ 0) (u : ℝ) :
    Function.Even (fun θ => scalarV J h (u,θ)) :=
  angularSolve_even (scalarQ_odd hJ he hdet) (scalarF_odd hJ he hi hdet) u

theorem frameData_reflect (hJ : ContDiff ℝ ∞ J) (hh : ∀ i, ContDiff ℝ ∞ (h i))
    (hdet : ∀ x, (frame J x).det ≠ 0) (hd : ∀ x, denominator J x ≠ 0)
    (he : IsEquivariant J) (hi : IsInvariant h) (p : Plane) (i : Fin 4) :
    frameData J h (reflect p) i = reflectionSign i * frameData J h p i := by
  have ev (x : Plane) : scalarV J h (reflect x) = 1 * scalarV J h x := by
    rw [one_mul]
    exact scalarV_even hJ he hi hdet x.1 x.2
  have ew := scalarWeight_reflect hJ he hdet
  have eo (x : Plane) : (scalarWeight J * scalarV J h) (reflect x) =
      -1 * (scalarWeight J * scalarV J h) x := by
    simp only [Pi.mul_apply, ev, ew]; ring
  have hs := scalarV_smooth hJ hh hdet hd
  fin_cases i
  · exact ev p
  · change scalarWeight J (reflect p) * scalarV J h (reflect p) =
      -1 * (scalarWeight J p * scalarV J h p)
    exact eo p
  · change du (scalarV J h) (reflect p) - h 0 (reflect p) / 2 =
      1 * (du (scalarV J h) p - h 0 p / 2)
    rw [du_reflect hs ev, hi]
    simp
  · change da (scalarWeight J * scalarV J h) (reflect p) - h 2 (reflect p) / 2 =
      1 * (da (scalarWeight J * scalarV J h) p - h 2 p / 2)
    rw [da_reflect (f := scalarWeight J * scalarV J h) ((scalarWeight_smooth hJ hdet).mul hs) eo, hi]
    simp [show (2:Fin 3) ≠ 1 by decide]

theorem linearInverse_equivariant (hJ : ContDiff ℝ ∞ J) (hh : ∀ i, ContDiff ℝ ∞ (h i))
    (hdet : ∀ x, (frame J x).det ≠ 0) (hd : ∀ x, denominator J x ≠ 0)
    (he : IsEquivariant J) (hi : IsInvariant h) :
    IsEquivariant (linearInverse J h) := by
  intro p i
  simp only [linearInverse, Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [inv_frame_reflect hJ he (hdet p), frameData_reflect hJ hh hdet hd he hi]
  linear_combination reflectionSign i * (frame J p)⁻¹ i j * frameData J h p j *
    (reflectionSign_sq j)

end Reflection

section Periods

def turn (p : Plane) : Plane := (p.1, p.2 + 2*Real.pi)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Plane → E}

theorem IsPeriodic.turn_eq {E : Type} {f : Plane → E} (hf : IsPeriodic f) (p : Plane) :
    f (turn p) = f p := hf p.1 p.2

theorem IsPeriodic.deriv_eq (hf : IsPeriodic f) (p : Plane) :
    fderiv ℝ f (turn p) = fderiv ℝ f p := by
  let s : Plane := (0,2*Real.pi)
  have hs : ∀ x : Plane, x+s = turn x := fun x => by ext <;> simp [s, turn]
  have he : (fun x => f (x+s)) = f := by
    funext x
    rw [hs, hf.turn_eq]
  rw [← hs, ← fderiv_comp_add_right, he]

theorem IsPeriodic.du (hf : IsPeriodic f) : IsPeriodic (du f) := by
  intro u θ
  exact congrArg (fun g : Plane →L[ℝ] E => g (1,0)) (hf.deriv_eq (u,θ))

theorem IsPeriodic.da (hf : IsPeriodic f) : IsPeriodic (da f) := by
  intro u θ
  exact congrArg (fun g : Plane →L[ℝ] E => g (0,1)) (hf.deriv_eq (u,θ))

theorem frame_periodic (hp : IsPeriodic J) : IsPeriodic (frame J) := by
  intro u θ
  let p := (u,θ)
  change frame J (turn p) = frame J p
  unfold frame
  rw [hp.du.turn_eq, hp.da.turn_eq, hp.du.du.turn_eq, hp.da.da.turn_eq]

theorem coefficient_periodic (hp : IsPeriodic J) (i : Fin 4) : IsPeriodic (coefficient J i) := by
  intro u θ
  let p := (u,θ)
  change coefficient J i (turn p) = coefficient J i p
  unfold coefficient
  rw [hp.da.du.turn_eq, (frame_periodic hp).turn_eq]

theorem scalarWeight_periodic (hp : IsPeriodic J) : IsPeriodic (scalarWeight J) := by
  intro u θ
  exact congrArg (fun y => 2 * y) (coefficient_periodic hp 2 u θ)

theorem denominator_periodic (hp : IsPeriodic J) : IsPeriodic (denominator J) := by
  intro u θ
  let p := (u,θ)
  change denominator J (turn p) = denominator J p
  simp only [denominator, (coefficient_periodic hp _).turn_eq]

theorem scalarQ_periodic (hp : IsPeriodic J) : IsPeriodic (scalarQ J) := by
  intro u θ
  let p := (u,θ)
  change scalarQ J (turn p) = scalarQ J p
  have hw := scalarWeight_periodic hp
  simp only [scalarQ, hw.du.turn_eq, hw.da.turn_eq, hw.turn_eq,
    (coefficient_periodic hp _).turn_eq, (denominator_periodic hp).turn_eq]

theorem scalarF_periodic (hp : IsPeriodic J) (hph : ∀ i, IsPeriodic (h i)) :
    IsPeriodic (scalarF J h) := by
  intro u θ
  let p := (u,θ)
  change scalarF J h (turn p) = scalarF J h p
  simp only [scalarF, (hph _).turn_eq, (coefficient_periodic hp _).turn_eq,
    (denominator_periodic hp).turn_eq]

theorem scalarV_periodic (hJ : ContDiff ℝ ∞ J) (hh : ∀ i, ContDiff ℝ ∞ (h i))
    (hdet : ∀ x, (frame J x).det ≠ 0) (hd : ∀ x, denominator J x ≠ 0)
    (he : IsEquivariant J) (hi : IsInvariant h)
    (hp : IsPeriodic J) (hph : ∀ i, IsPeriodic (h i)) : IsPeriodic (scalarV J h) :=
  angularSolve_periodic (scalarQ_smooth hJ hdet hd) (scalarF_smooth hJ hh hdet hd).continuous
    (scalarQ_odd hJ he hdet) (scalarF_odd hJ he hi hdet)
    (scalarQ_periodic hp) (scalarF_periodic hp hph)

theorem linearInverse_periodic (hJ : ContDiff ℝ ∞ J) (hh : ∀ i, ContDiff ℝ ∞ (h i))
    (hdet : ∀ x, (frame J x).det ≠ 0) (hd : ∀ x, denominator J x ≠ 0)
    (he : IsEquivariant J) (hi : IsInvariant h)
    (hp : IsPeriodic J) (hph : ∀ i, IsPeriodic (h i)) : IsPeriodic (linearInverse J h) := by
  have hv := scalarV_periodic hJ hh hdet hd he hi hp hph
  have hw := scalarWeight_periodic hp
  have hwv : IsPeriodic (scalarWeight J * scalarV J h) := fun u => (hw u).mul (hv u)
  intro u θ
  let p := (u,θ)
  change linearInverse J h (turn p) = linearInverse J h p
  simp only [linearInverse, frameData, (frame_periodic hp).turn_eq, hv.turn_eq, hw.turn_eq,
    hv.du.turn_eq, hwv.da.turn_eq, (hph _).turn_eq]

end Periods

section Support

/-- A zero tensor on a parallel produces a zero scalar solution on that parallel. -/
theorem scalarV_eq_zero_of_slice (J : Surface) {u : ℝ}
    (hz : ∀ i θ, h i (u,θ) = 0) (θ : ℝ) : scalarV J h (u,θ) = 0 := by
  apply angularSolve_eq_zero_of_slice
  intro t
  simp [scalarF, hz]

/-- A zero tensor on a radial neighborhood produces a zero variation there,
independently of the regularity of the data away from this neighborhood. -/
theorem linearInverse_eq_zero_of_collar (J : Surface) {u : ℝ}
    (hz : ∀ᶠ t in nhds u, ∀ i θ, h i (t,θ) = 0) (θ : ℝ) :
    linearInverse J h (u,θ) = 0 := by
  have hu : ∀ᶠ x in nhds (u,θ), ∀ i s, h i (x.1,s) = 0 :=
    (continuous_fst.tendsto (u,θ)).eventually hz
  have hv : scalarV J h =ᶠ[nhds (u,θ)] (fun _ => 0) := by
    filter_upwards [hu] with x hx
    exact scalarV_eq_zero_of_slice J hx x.2
  have hw : scalarWeight J * scalarV J h =ᶠ[nhds (u,θ)] (fun _ => 0) := by
    filter_upwards [hv] with x hx
    simp [hx]
  have hdata : frameData J h (u,θ) = 0 := by
    have h0 : ∀ i s, h i (u,s) = 0 := hz.self_of_nhds
    funext i
    fin_cases i <;>
      simp [frameData, du, da, hv.eq_of_nhds, hv.fderiv_eq, hw.fderiv_eq, h0]
  simp [linearInverse, hdata]

end Support

end HyperbolicSpace.Annulus
