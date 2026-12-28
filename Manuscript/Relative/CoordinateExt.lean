import Manuscript.Relative.Coordinates
import HyperbolicSpace.LinearSymmetry

/-! Global representatives for the reflected annular data. We average the
Seeley extensions with their signed reflections before applying the inverse. -/

noncomputable section
open Set HyperbolicSpace
open scoped ContDiff
namespace Manuscript.Relative

variable {a b : ℝ} {n : ℕ} [NeZero n] {p : Plane}

def signedExtend (h : a < b) (i : Fin n) :
    scalars a b →ₗ[ℝ] (Plane → ℝ) where
  toFun f p := (1/2) * ((scalarExtend h f).val p +
    (if i = 1 then -1 else 1) * (scalarExtend h f).val (reflect p))
  map_add' f g := by
    funext p
    simp only [map_add,Submodule.coe_add,Pi.add_apply]
    ring
  map_smul' t f := by
    funext p
    simp only [map_smul,Submodule.coe_smul,Pi.smul_apply, RingHom.id_apply,smul_eq_mul]
    ring

theorem signedExtend_smooth (h : a < b) (i : Fin n) (f : scalars a b) :
    ContDiff ℝ ∞ (signedExtend h i f) := by
  have hs : Torus.Smooth (2*(b-a)) (scalarExtend h f).val := (scalarExtend h f).property
  exact contDiff_const.mul (hs.1.add
    (contDiff_const.mul (hs.1.comp (show ContDiff ℝ ∞ reflect by unfold reflect; fun_prop))))

theorem signedExtend_periodic (h : a < b) (i : Fin n) (f : scalars a b) :
    Annulus.IsPeriodic (signedExtend h i f) := by
  intro u θ
  have hs : Torus.Smooth (2*(b-a)) (scalarExtend h f).val := (scalarExtend h f).property
  have hp := hs.2.2 (u,-(θ + 2*Real.pi))
  dsimp only at hp
  rw [show -(θ + 2*Real.pi) + 2*Real.pi = -θ by ring] at hp
  simp only [signedExtend,LinearMap.coe_mk,AddHom.coe_mk,reflect]
  rw [hs.2.2 (u,θ),hp]

theorem signedExtend_reflect (h : a < b) (i : Fin n) (f : scalars a b) (p : Plane) :
    signedExtend h i f (reflect p) = (if i = 1 then -1 else 1) * signedExtend h i f p := by
  simp only [signedExtend,LinearMap.coe_mk,AddHom.coe_mk,show reflect (reflect p) = p by simp [reflect]]
  split <;> ring

theorem signedExtend_eq (h : a < b) (i : Fin n) (f : scalars a b) (hp : p ∈ strip a b)
    (he : f.val (reflect p) = if i = 1 then -f.val p else f.val p) :
    signedExtend h i f p = f.val p := by
  simp only [signedExtend,LinearMap.coe_mk,AddHom.coe_mk]
  rw [scalarExtend_eq h f hp, scalarExtend_eq h f (show reflect p ∈ strip a b from hp),he]
  split <;> ring

def fieldExt (h : a < b) : equivariantFields a b →ₗ[ℝ] (Plane → Ambient) where
  toFun J p i := signedExtend h i (J.val i) p
  map_add' J K := by
    funext p i
    exact congrFun (map_add (signedExtend h i) (J.val i) (K.val i)) p
  map_smul' c J := by
    funext p i
    exact congrFun (map_smul (signedExtend h i) c (J.val i)) p

theorem fieldExt_smooth (h : a < b) (J : equivariantFields a b) :
    ContDiff ℝ ∞ (fieldExt h J) :=
  contDiff_pi.mpr fun i => signedExtend_smooth h i (J.val i)

theorem fieldExt_periodic (h : a < b) (J : equivariantFields a b) :
    Annulus.IsPeriodic (fieldExt h J) :=
  fun u θ => funext fun i => signedExtend_periodic h i (J.val i) u θ

theorem fieldExt_equivariant (h : a < b) (J : equivariantFields a b) :
    Annulus.IsEquivariant (fieldExt h J) :=
  fun p i => signedExtend_reflect h i (J.val i) p

theorem fieldExt_eq (h : a < b) (J : equivariantFields a b) (i : Fin 4) (hp : p ∈ strip a b) :
    fieldExt h J p i = (J.val i).val p :=
  signedExtend_eq h i (J.val i) hp (J.property i p hp)

def tensorExt (h : a < b) : flatTensors a b →ₗ[ℝ] Annulus.Tensor where
  toFun D i := signedExtend h i (flatTensorsInclusion a b D i)
  map_add' D G := funext fun i => map_add (signedExtend h i) (flatTensorsInclusion a b D i)
    (flatTensorsInclusion a b G i)
  map_smul' c D := funext fun i => map_smul (signedExtend h i) c (flatTensorsInclusion a b D i)

theorem tensorExt_smooth (h : a < b) (D : flatTensors a b) (i : Fin 3) :
    ContDiff ℝ ∞ (tensorExt h D i) :=
  signedExtend_smooth h i (flatTensorsInclusion a b D i)

theorem tensorExt_periodic (h : a < b) (D : flatTensors a b) (i : Fin 3) :
    Annulus.IsPeriodic (tensorExt h D i) :=
  signedExtend_periodic h i (flatTensorsInclusion a b D i)

theorem tensorExt_invariant (h : a < b) (D : flatTensors a b) :
    Annulus.IsInvariant (tensorExt h D) :=
  fun p i => signedExtend_reflect h i (flatTensorsInclusion a b D i) p

theorem tensorExt_eq (h : a < b) (D : flatTensors a b) (i : Fin 3) (hp : p ∈ strip a b) :
    tensorExt h D i p = (D.val i).val p :=
  signedExtend_eq h i (flatTensorsInclusion a b D i) hp (D.property i p hp)

end Manuscript.Relative
