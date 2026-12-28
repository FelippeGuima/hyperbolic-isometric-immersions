import Manuscript.Relative.FlatTame

/-! # Continuous projection on the smooth double

The image consists of the torus functions obtained by periodic extension
by zero. All assertions of continuity use the derivative grading. -/

noncomputable section
open Set
open scoped NNReal
namespace Manuscript.Relative

variable {a b : ℝ}

def flatProjection (h : a < b) : Torus.space (2*(b-a)) →ₗ[ℝ] Torus.space (2*(b-a)) :=
  (flatInsert h).comp (flatProject h)

theorem flatProjection_fixed (h : a < b) (f : flatFields a b) :
    flatProjection h (flatInsert h f) = flatInsert h f :=
  congrArg (flatInsert h) (flatProject_leftInverse h f)

theorem flatProjection_idempotent (h : a < b) :
    ∀ g, flatProjection h (flatProjection h g) = flatProjection h g :=
  fun g => flatProjection_fixed h (flatProject h g)

theorem flatProjection_range (h : a < b) :
    LinearMap.range (flatProjection h) = LinearMap.range (flatInsert h) := by
  ext g
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨flatProject h w,rfl⟩
  · rintro ⟨f,rfl⟩
    exact ⟨flatInsert h f,flatProjection_fixed h f⟩

theorem flatProjection_bound (h : a < b) (hL : 0 < 2*(b-a)) (k : ℕ) :
    ∃ C > (0:ℝ), ∀ g : Torus.space (2*(b-a)),
      (Torus.grading hL).norm k (flatProjection h g) ≤ C * (Torus.grading hL).norm k g := by
  obtain ⟨C,hC,hb⟩ := flatProject_bound h hL k
  exact ⟨C,hC,fun g => (flatInsert_bound h hL k (flatProject h g)).trans (hb g)⟩

private theorem continuous_of_grade_bound {E F : Type}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {p : ℕ → Seminorm ℝ E} {q : ℕ → Seminorm ℝ F}
    (hp : WithSeminorms p) (hq : WithSeminorms q) (T : E →ₗ[ℝ] F)
    (hb : ∀ k, ∃ C > (0:ℝ), ∀ x, q k (T x) ≤ C * p k x) : Continuous T := by
  refine Seminorm.continuous_from_bounded hp hq T ?_
  intro k
  obtain ⟨C,hC,h⟩ := hb k
  refine ⟨{k},⟨C,hC.le⟩,?_⟩
  rw [Finset.sup_singleton]
  exact h

theorem flatProjection_continuous (h : a < b) (hL : 0 < 2*(b-a))
    [TopologicalSpace (Torus.space (2*(b-a)))] (ht : WithSeminorms (Torus.grading hL).norm) :
    Continuous (flatProjection h) :=
  continuous_of_grade_bound ht ht (flatProjection h) (flatProjection_bound h hL)

theorem flatProject_continuous (h : a < b) (hL : 0 < 2*(b-a))
    [TopologicalSpace (Torus.space (2*(b-a)))] [TopologicalSpace (flatFields a b)]
    (ht : WithSeminorms (Torus.grading hL).norm) (hf : WithSeminorms (flatGrading h).norm) :
    Continuous (flatProject h) :=
  continuous_of_grade_bound ht hf (flatProject h) (flatProject_bound h hL)

theorem flatInsert_continuous (h : a < b) (hL : 0 < 2*(b-a))
    [TopologicalSpace (Torus.space (2*(b-a)))] [TopologicalSpace (flatFields a b)]
    (ht : WithSeminorms (Torus.grading hL).norm) (hf : WithSeminorms (flatGrading h).norm) :
    Continuous (flatInsert h) :=
  continuous_of_grade_bound hf ht (flatInsert h)
    (fun k => ⟨1,zero_lt_one,fun f => by simpa using flatInsert_bound h hL k f⟩)

end Manuscript.Relative
