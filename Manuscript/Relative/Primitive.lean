import Manuscript.Relative.PrimitiveBounds

/-! # Angular integration of the odd part of a field on the annulus -/

noncomputable section
open HyperbolicSpace.Annulus Real Set
open scoped ContDiff
namespace Manuscript.Relative

variable {a b : ℝ}

private def mirror : Plane ≃ₗᵢ[ℝ] Plane where
  toFun := reflect
  invFun := reflect
  left_inv := fun p => by simp [reflect]
  right_inv := fun p => by simp [reflect]
  map_add' p q := by ext <;> simp [reflect,add_comm]
  map_smul' r p := by ext <;> simp [reflect]
  norm_map' p := by simp [reflect,Prod.norm_def]

private def oddLift (h : a < b) (f : scalars a b) : Plane → ℝ :=
  (1/2:ℝ) • (scalarExtend h f).val + (-(1/2):ℝ) • ((scalarExtend h f).val ∘ mirror)

private theorem oddLift_apply (h : a < b) (f : scalars a b) (p : Plane) :
    oddLift h f p = 1/2 * (scalarExtend h f).val p +
      -(1/2) * (scalarExtend h f).val (reflect p) := rfl

private theorem oddLift_eq (h : a < b) (f : scalars a b)
    (ho : ∀ p ∈ strip a b, f.val (reflect p) = -f.val p) {p : Plane}
    (hp : p ∈ strip a b) : oddLift h f p = f.val p := by
  rw [oddLift_apply,scalarExtend_eq h f hp,scalarExtend_eq h f
    (show reflect p ∈ strip a b from hp),ho p hp]
  ring

private theorem oddLift_odd (h : a < b) (f : scalars a b) (u : ℝ) :
    Function.Odd (fun θ => oddLift h f (u,θ)) := by
  intro θ
  simp only [oddLift_apply,reflect,neg_neg]
  ring

private theorem oddLift_smooth (h : a < b) (f : scalars a b) :
    ContDiff ℝ ∞ (oddLift h f) := by
  have hf := (show Torus.Smooth _ _ from (scalarExtend h f).property).1
  exact (hf.const_smul (1/2:ℝ)).add ((hf.comp mirror.contDiff).const_smul (-(1/2):ℝ))

private theorem integral_periodic (h : a < b) (f : scalars a b) (u : ℝ) :
    Function.Periodic (fun θ => angularPrimitive (oddLift h f) (u,θ)) (2*π) := by
  apply angularPrimitive_periodic (oddLift_smooth h f).continuous (oddLift_odd h f) _ u
  intro v θ
  have hp : Function.Periodic (fun t => (scalarExtend h f).val (v,t)) (2*π) :=
    fun t => (show Torus.Smooth _ _ from (scalarExtend h f).property).2.2 (v,t)
  simp only [oddLift_apply,reflect]
  rw [show -(θ+2*π) = -θ - 2*π by ring]
  exact congrArg₂ (fun x y : ℝ => 1/2*x + -(1/2)*y) (hp θ) (hp.sub_eq (-θ))

private theorem integral_smoothCylinder (h : a < b) (f : scalars a b) :
    smoothCylinder a b (angularPrimitive (oddLift h f)) :=
  ⟨(angularPrimitive_smooth (oddLift_smooth h f)).contDiffOn,
    fun p _ => integral_periodic h f p.1 p.2⟩

/-- Integrate the odd part from the fixed meridian. -/
def primitive (h : a < b) : scalars a b →ₗ[ℝ] scalars a b where
  toFun f := ⟨zeroExtend a b (angularPrimitive (oddLift h f)),
    zeroExtend_scalar (integral_smoothCylinder h f)⟩
  map_add' f g := by
    have he (p : Plane) : oddLift h (f+g) p = oddLift h f p + oddLift h g p := by
      simp only [oddLift_apply,map_add,Submodule.coe_add,Pi.add_apply]
      ring
    apply scalar_ext
    intro p hp
    dsimp only [Submodule.coe_add,Pi.add_apply]
    rw [zeroExtend_eq _ hp,zeroExtend_eq _ hp,zeroExtend_eq _ hp]
    have hc (w : scalars a b) : Continuous (fun t => oddLift h w (p.1,t)) :=
      (oddLift_smooth h w).continuous.comp (continuous_const.prodMk continuous_id)
    simp only [angularPrimitive, he]
    exact intervalIntegral.integral_add ((hc f).intervalIntegrable ..)
      ((hc g).intervalIntegrable ..)
  map_smul' r f := by
    have he (p : Plane) : oddLift h (r • f) p = r • oddLift h f p := by
      simp only [oddLift_apply,map_smul,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul]
      ring
    apply scalar_ext
    intro p hp
    dsimp only [Submodule.coe_smul_of_tower,Pi.smul_apply,RingHom.id_apply]
    rw [zeroExtend_eq _ hp,zeroExtend_eq _ hp]
    simp only [angularPrimitive,he,intervalIntegral.integral_smul]

private theorem primitive_eq (h : a < b) (f : scalars a b) :
    EqOn (primitive h f).val (angularPrimitive (oddLift h f)) (strip a b) :=
  fun _ hp => zeroExtend_eq (angularPrimitive (oddLift h f)) hp

theorem primitive_apply (h : a < b) (f : scalars a b)
    (ho : ∀ p ∈ strip a b, f.val (reflect p) = -f.val p) {p : Plane}
    (hp : p ∈ strip a b) : (primitive h f).val p = ∫ t in (0:ℝ)..p.2, f.val (p.1,t) := by
  rw [primitive_eq h f hp,angularPrimitive]
  exact intervalIntegral.integral_congr fun t _ => oddLift_eq h f ho
    (show (p.1,t) ∈ strip a b from hp)

theorem primitive_even (h : a < b) (f : scalars a b) {p : Plane}
    (hp : p ∈ strip a b) : (primitive h f).val (reflect p) = (primitive h f).val p := by
  rw [primitive_eq h f hp,primitive_eq h f (show reflect p ∈ strip a b from hp)]
  exact angularPrimitive_even (oddLift_odd h f) p.1 p.2

theorem primitive_angular (h : a < b) (f : scalars a b)
    (ho : ∀ p ∈ strip a b, f.val (reflect p) = -f.val p) {p : Plane}
    (hp : p ∈ strip a b) :
    fderivWithin ℝ (primitive h f).val (strip a b) p (0,1) = f.val p := by
  rw [fderivWithin_congr (primitive_eq h f) (primitive_eq h f hp),
    fderivWithin_eq_fderiv (strip_uniqueDiff h p hp)
      ((angularPrimitive_smooth (oddLift_smooth h f)).differentiable (by simp) p),
    angularPrimitive_angular (oddLift_smooth h f), oddLift_eq h f ho hp]

private theorem oddLift_jet (h : a < b) (f : scalars a b) (i : ℕ) {u M : ℝ}
    (hu : u ∈ Icc a b)
    (hb : ∀ t, ‖iteratedFDerivWithin ℝ i f.val (strip a b) (u,t)‖ ≤ M) (θ : ℝ) :
    ‖iteratedFDeriv ℝ i (oddLift h f) (u,θ)‖ ≤ M := by
  have hf := (show Torus.Smooth _ _ from (scalarExtend h f).property).1
  have hf' := hf.comp mirror.contDiff
  have hg (t : ℝ) : ‖iteratedFDeriv ℝ i (scalarExtend h f).val (u,t)‖ ≤ M := by
    have hp : (u,t) ∈ strip a b := hu
    rw [← iteratedFDerivWithin_eq_iteratedFDeriv (strip_uniqueDiff h)
      (contDiff_infty.mp hf i).contDiffAt hp,iteratedFDerivWithin_congr (scalarExtend_eq h f) hp i]
    exact hb t
  have h₁ : ContDiff ℝ (i : WithTop ℕ∞) ((1/2:ℝ) • (scalarExtend h f).val) := (contDiff_infty.mp hf i).const_smul (1/2:ℝ)
  have h₂ : ContDiff ℝ (i : WithTop ℕ∞) ((-(1/2):ℝ) • ((scalarExtend h f).val ∘ mirror)) := (contDiff_infty.mp hf' i).const_smul (-(1/2):ℝ)
  rw [oddLift,iteratedFDeriv_add_apply h₁.contDiffAt h₂.contDiffAt,
    iteratedFDeriv_const_smul_apply (contDiff_infty.mp hf i).contDiffAt,
    iteratedFDeriv_const_smul_apply (contDiff_infty.mp hf' i).contDiffAt]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,norm_neg,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2),
    mirror.norm_iteratedFDeriv_comp_right]
  change 1/2 * ‖iteratedFDeriv ℝ i (scalarExtend h f).val (u,θ)‖ +
     1/2 * ‖iteratedFDeriv ℝ i (scalarExtend h f).val (u,-θ)‖ ≤ M
  linarith [hg θ, hg (-θ)]

theorem primitive_jet_bound (h : a < b) (f : scalars a b) (j : ℕ) {u M : ℝ}
    (hu : u ∈ Icc a b)
    (hb : ∀ i ≤ j, ∀ t, ‖iteratedFDerivWithin ℝ i f.val (strip a b) (u,t)‖ ≤ M) (θ : ℝ) :
    ‖iteratedFDerivWithin ℝ j (primitive h f).val (strip a b) (u,θ)‖ ≤ (2*π+j)*M := by
  have hp : (u,θ) ∈ strip a b := hu
  rw [iteratedFDerivWithin_congr (primitive_eq h f) hp j,
    iteratedFDerivWithin_eq_iteratedFDeriv (strip_uniqueDiff h)
      (contDiff_infty.mp (angularPrimitive_smooth (oddLift_smooth h f)) j).contDiffAt hp]
  exact angular_jet_bound (oddLift_smooth h f) (integral_periodic h f) j
    (fun i hi => oddLift_jet h f i hu (hb i hi)) θ

theorem primitive_bound (h : a < b) (k : ℕ) (f : scalars a b) :
    (scalarGrading h).norm k (primitive h f) ≤ (2*π+k) * (scalarGrading h).norm k f := by
  have hb := (scalarGrading h).bound k f
  refine Grading.upper.le ⟨mul_nonneg (by positivity) hb.1,fun i hi p hp => ?_⟩
  refine (primitive_jet_bound h f i (u := p.1) hp
    (fun j hj t => hb.2 j (hj.trans hi) (p.1,t) hp) p.2).trans ?_
  exact mul_le_mul_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr hi) _) hb.1

theorem primitive_flat (h : a < b) (f : scalars a b) (hz : flat a b f.val) :
    (primitive h f).val ∈ flatFields a b := by
  refine mem_flatFields.mpr ⟨(primitive h f).property,?_⟩
  intro u hu θ j
  have hp : u ∈ Icc a b := by
    rcases hu with rfl | rfl <;> exact ⟨by linarith,by linarith⟩
  apply norm_le_zero_iff.mp
  exact (primitive_jet_bound h f j (M := 0) hp
    (fun i _ t => by rw [hz u hu t, norm_zero]) θ).trans (by rw [mul_zero])

end Manuscript.Relative
