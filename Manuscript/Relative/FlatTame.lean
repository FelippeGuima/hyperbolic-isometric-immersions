import Manuscript.Relative.FlatInsertion
import Manuscript.Relative.ScalarTame

/-! # The flat summand of the smooth double

Restrict to the opposite half of the torus and extend that restriction.
Subtracting this extension leaves a torus function zero on the opposite
half, so every derivative vanishes at the two seams. -/

noncomputable section
open Set
open scoped ContDiff NNReal
namespace Manuscript.Relative

variable {a b : ℝ}

private theorem other_lt (h : a < b) : b < b+(b-a) := by linarith

private theorem other_length (a b : ℝ) : 2*((b+(b-a))-b) = 2*(b-a) := by ring

private def periodCast {L L' : ℝ} (he : L = L') : Torus.space L →ₗ[ℝ] Torus.space L' where
  toFun g := ⟨g.val, by rw [← he]; exact g.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Extend the restriction to the other half, using the same period. -/
def opposite (h : a < b) : Torus.space (2*(b-a)) →ₗ[ℝ] Torus.space (2*(b-a)) :=
  (periodCast (other_length a b)).comp ((scalarExtend (other_lt h)).comp
    (torusRestrict b (b+(b-a)) _))

theorem opposite_eq (h : a < b) (g : Torus.space (2*(b-a))) :
    EqOn (opposite h g).val g.val (strip b (b+(b-a))) :=
  (scalarExtend_eq (other_lt h) _).trans (torusRestrict_eq g)

theorem opposite_bound (h : a < b) (hL : 0 < 2*(b-a)) (k : ℕ) :
    ∃ C > (0:ℝ), ∀ g : Torus.space (2*(b-a)),
      (Torus.grading hL).norm k (opposite h g) ≤ C * (Torus.grading hL).norm k g := by
  have hL' : 0 < 2*((b+(b-a))-b) := by rw [other_length]; exact hL
  obtain ⟨C,hC,hb⟩ := scalarExtend_bound (other_lt h) hL' k
  refine ⟨C,hC,fun g => ?_⟩
  exact (hb (torusRestrict _ _ _ g)).trans
    (mul_le_mul_of_nonneg_left (torusRestrict_bound (other_lt h) hL k g) hC.le)

private theorem other_vanish_flat (h : a < b) (g : Torus.space (2*(b-a)))
    (hz : EqOn g.val 0 (strip b (b+(b-a)))) :
    flat a b (torusRestrict a b _ g).val := by
  have hg : Torus.Smooth (2*(b-a)) g.val := g.property
  intro u hu θ n
  have hv (p : Plane) (hp : p ∈ strip b (b+(b-a))) : iteratedFDeriv ℝ n g.val p = 0 := by
    rw [← iteratedFDerivWithin_eq_iteratedFDeriv (strip_uniqueDiff (other_lt h))
      (contDiff_infty.mp hg.1 n).contDiffAt hp, iteratedFDerivWithin_congr hz hp n]
    change iteratedFDerivWithin ℝ n (fun _ => (0:ℝ)) _ _ = 0
    simp [iteratedFDerivWithin_zero_fun]
  have hu' : (u,θ) ∈ strip a b := by
    change u ∈ Icc a b
    rcases hu with rfl | rfl <;> exact ⟨by linarith,by linarith⟩
  rw [torusRestrict_jet h g n hu']
  rcases hu with rfl | rfl
  · refine (hg.radialJet n θ u).symm.trans (hv _ ?_)
    change u + 2*(b-u) ∈ Icc b (b+(b-u))
    exact ⟨by linarith,by linarith⟩
  · exact hv _ ⟨le_rfl,(other_lt h).le⟩

/-- The retraction onto the flat fields. Its domain consists of fields on
the whole double, so the opposite-half restriction is independent input. -/
def flatProject (h : a < b) : Torus.space (2*(b-a)) →ₗ[ℝ] flatFields a b where
  toFun g := ⟨(torusRestrict a b _ (g - opposite h g)).val,mem_flatFields.mpr
    ⟨(torusRestrict _ _ _ _).property,other_vanish_flat h _ (fun p hp =>
      sub_eq_zero.mpr ((opposite_eq h g) hp).symm)⟩⟩
  map_add' g g' := by
    apply Subtype.ext
    change (torusRestrict a b _ (g+g' - opposite h (g+g'))).val = _
    rw [map_add,add_sub_add_comm,map_add]
    rfl
  map_smul' r g := by
    apply Subtype.ext
    change (torusRestrict a b _ (r • g - opposite h (r • g))).val = _
    rw [map_smul,← smul_sub r g (opposite h g),map_smul]
    rfl

theorem flatProject_leftInverse (h : a < b) :
    Function.LeftInverse (flatProject h) (flatInsert h) := by
  intro f
  have hz : torusRestrict b (b+(b-a)) _ (flatInsert h f) = 0 :=
    scalar_ext ((torusRestrict_eq (flatInsert h f)).trans (flatInsert_other h f))
  have he : opposite h (flatInsert h f) = 0 := by
    simp only [opposite,LinearMap.comp_apply,hz,map_zero]
  apply Subtype.ext
  change (torusRestrict a b _ (flatInsert h f - opposite h (flatInsert h f))).val = _
  rw [he,sub_zero]
  exact congrArg Subtype.val (scalar_ext (g := flatInclusion a b f)
    ((torusRestrict_eq (flatInsert h f)).trans (flatInsert_eq h f)))

theorem flatProject_bound (h : a < b) (hL : 0 < 2*(b-a)) (k : ℕ) :
    ∃ C > (0:ℝ), ∀ g : Torus.space (2*(b-a)),
      (flatGrading h).norm k (flatProject h g) ≤ C * (Torus.grading hL).norm k g := by
  obtain ⟨C,hC,hb⟩ := opposite_bound h hL k
  refine ⟨1+C,by positivity,fun g => ?_⟩
  refine (torusRestrict_bound h hL k (g - opposite h g)).trans ?_
  rw [add_mul,one_mul]
  exact (map_sub_le_add _ _ _).trans (add_le_add le_rfl (hb g))

theorem flat_bare (h : a < b)
    (hT : ∀ L : ℝ, ∀ hL : 0 < L, Hamilton.BareTame.{0,0} (Torus.grading hL).norm) :
    Hamilton.BareTame.{0,0} (flatGrading h).norm := by
  have hL : 0 < 2*(b-a) := by linarith
  exact (hT _ hL).summand (flatGrading h).mono (flatInsert h) (flatProject h)
    (flatProject_leftInverse h)
    ⟨0,0,fun k _ => ⟨1,zero_lt_one,fun f => by simpa using flatInsert_bound h hL k f⟩⟩
    ⟨0,0,fun k _ => flatProject_bound h hL k⟩

end Manuscript.Relative
