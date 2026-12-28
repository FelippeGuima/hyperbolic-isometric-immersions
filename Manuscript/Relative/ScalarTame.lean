import Manuscript.Relative.Scalars
import Manuscript.Torus.Space
import Manuscript.Seeley.Extension
import Manuscript.Hamilton.Bare

/-! # Scalar fields as a tame summand of the smooth double

Restriction gives the canonical representative on the closed strip.
Seeley's extension supplies a linear section bounded at each grade. -/

noncomputable section
open Set
open scoped ContDiff
namespace Manuscript.Relative

variable {a b L : ℝ}

theorem zeroExtend_scalar {f : Plane → ℝ} (hf : smoothCylinder a b f) :
    zeroExtend a b f ∈ scalars a b := by
  refine mem_scalars.mpr ⟨⟨hf.1.congr (fun _ hp => zeroExtend_eq _ hp),?_⟩,
    fun _ hp => zeroExtend_eq_zero _ hp⟩
  intro p hp
  rw [zeroExtend_eq f (show (p.1,p.2 + 2*Real.pi) ∈ strip a b from hp),
    zeroExtend_eq f hp, hf.2 p hp]

def torusRestrict (a b L : ℝ) : Torus.space L →ₗ[ℝ] scalars a b where
  toFun f := ⟨zeroExtend a b f.val,zeroExtend_scalar
    ⟨(show Torus.Smooth L f.val from f.property).1.contDiffOn,
      fun p _ => (show Torus.Smooth L f.val from f.property).2.2 p⟩⟩
  map_add' f g := by
    apply scalar_ext
    intro p hp
    change zeroExtend a b (f.val+g.val) p = zeroExtend a b f.val p + zeroExtend a b g.val p
    rw [zeroExtend_eq _ hp,zeroExtend_eq _ hp,zeroExtend_eq _ hp]
    rfl
  map_smul' r f := by
    apply scalar_ext
    intro p hp
    change zeroExtend a b (r • f.val) p = r • zeroExtend a b f.val p
    rw [zeroExtend_eq _ hp,zeroExtend_eq _ hp]
    rfl

theorem torusRestrict_eq (g : Torus.space L) :
    EqOn (torusRestrict a b L g).val g.val (strip a b) := fun _ hp => zeroExtend_eq g.val hp

theorem torusRestrict_jet (h : a < b) (g : Torus.space L) (i : ℕ) {p : Plane}
    (hp : p ∈ strip a b) :
    iteratedFDerivWithin ℝ i (torusRestrict a b L g).val (strip a b) p =
      iteratedFDeriv ℝ i g.val p := by
  rw [iteratedFDerivWithin_congr (torusRestrict_eq g) hp i]
  exact iteratedFDerivWithin_eq_iteratedFDeriv (strip_uniqueDiff h)
    (contDiff_infty.mp (show Torus.Smooth L g.val from g.property).1 i).contDiffAt hp

theorem torusRestrict_bound (h : a < b) (hL : 0 < L) (k : ℕ) (g : Torus.space L) :
    (scalarGrading h).norm k (torusRestrict a b L g) ≤ (Torus.grading hL).norm k g := by
  refine Grading.upper.le ⟨apply_nonneg _ _,fun i hi p hp => ?_⟩
  rw [torusRestrict_jet h g i hp]
  exact Torus.grade_bound hL g k i hi p

private theorem extend_zero (h : a < b) : Seeley.extend h 0 = 0 := by
  have hz : Seeley.Smooth a b 0 := ⟨contDiffOn_const,fun _ _ => rfl⟩
  have h' := (Seeley.extend_spec h).2.2.1 0 0 hz hz 1
  simp only [one_smul,add_zero] at h'
  exact (add_left_cancel (show Seeley.extend h 0 + Seeley.extend h 0 =
    Seeley.extend h 0 + 0 by rw [add_zero]; exact h'.symm))

def scalarExtend (h : a < b) : scalars a b →ₗ[ℝ] Torus.space (2*(b-a)) where
  toFun f := ⟨Seeley.extend h f.val, by
    have hd := ((Seeley.extend_spec h).1 _ (scalar_seeley f)).2
    exact ⟨hd.1,hd.2.2,fun p => hd.2.1 p trivial⟩⟩
  map_add' f g := by
    apply Subtype.ext
    simpa only [one_smul] using
      (Seeley.extend_spec h).2.2.1 _ _ (scalar_seeley f) (scalar_seeley g) 1
  map_smul' r f := by
    apply Subtype.ext
    have hz : Seeley.Smooth a b 0 := ⟨contDiffOn_const,fun _ _ => rfl⟩
    simpa only [add_zero,extend_zero] using
      (Seeley.extend_spec h).2.2.1 _ _ (scalar_seeley f) hz r

theorem scalarExtend_eq (h : a < b) (f : scalars a b) :
    EqOn (scalarExtend h f).val f.val (strip a b) := by
  rw [strip_eq_band]
  exact ((Seeley.extend_spec h).1 _ (scalar_seeley f)).1

theorem scalarExtend_bound (h : a < b) (hL : 0 < 2*(b-a)) (k : ℕ) :
    ∃ C > (0:ℝ), ∀ f : scalars a b,
      (Torus.grading hL).norm k (scalarExtend h f) ≤ C * (scalarGrading h).norm k f := by
  obtain ⟨C,hC,hb⟩ := (Seeley.extend_spec h).2.2.2 k
  refine ⟨C,hC,fun f => ?_⟩
  obtain ⟨hM,hm⟩ := (scalarGrading h).bound k f
  have hm' : Seeley.Bounds (Seeley.band a b) k f.val ((scalarGrading h).norm k f) := by
    rw [← strip_eq_band]
    exact hm
  exact Grading.upper.le ⟨mul_nonneg hC.le hM,hb _ (scalar_seeley f) _ hM hm'⟩

theorem scalar_bare (h : a < b)
    (hT : ∀ L : ℝ, ∀ hL : 0 < L, Hamilton.BareTame.{0,0} (Torus.grading hL).norm) :
    Hamilton.BareTame.{0,0} (scalarGrading h).norm := by
  have hL : 0 < 2*(b-a) := by linarith
  refine (hT _ hL).summand (scalarGrading h).mono (scalarExtend h)
    (torusRestrict a b _) ?_ ⟨0,0,fun k _ => scalarExtend_bound h hL k⟩
    ⟨0,0,fun k _ => ⟨1,zero_lt_one,fun g => by
      simpa using torusRestrict_bound h hL k g⟩⟩
  intro f
  exact scalar_ext ((torusRestrict_eq (scalarExtend h f)).trans (scalarExtend_eq h f))

end Manuscript.Relative
