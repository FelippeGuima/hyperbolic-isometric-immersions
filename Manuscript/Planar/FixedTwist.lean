import Manuscript.Planar.Twist

/-! Uniform limiting order for every fixed speed satisfying (iv-twist-bound), §5. -/

noncomputable section
open Set Real

namespace HyperbolicPlane.Profiles.Planar
open private switchPair switchPair_compact modulation modulation_smooth phase_dt
  limitingCurl_eq uniform_slice_order from Manuscript.Planar.Twist

/-- The projected speed cannot exceed the full speed. Thus (iv-twist-bound)
also bounds the time derivative of the phase itself away from zero. -/
private theorem phase_dt_lower {g : Geometry} (hg : Admissible g.seed g.speed g.c g.E)
    (p : Plane) (ht : (radius g p.1 / cosh p.1) * dt (phase g) p > 3) :
    3 < dt (phase g) p := by
  have hr : radius g p.1 / cosh p.1 ≤ 1 := by
    rw [div_le_one (cosh_pos _), radius_eq hg]
    exact (sqrt_le_iff.mpr ⟨(cosh_pos _).le, sub_le_self _ (sq_nonneg _)⟩)
  have hpos : 0 < dt (phase g) p :=
    pos_of_mul_pos_right (lt_trans (by norm_num : (0:ℝ) < 3) ht)
      (div_pos (radius_pos hg _) (cosh_pos _)).le
  exact ht.trans_le (mul_le_of_le_one_left hpos.le hr)

/-- Every prescribed positive twist satisfying the pointwise bound gives a
single order and lower bound on all closed cells. Restrict the compact set of
switch pairs by the closed inequalities at every angle, keeping all active pairs. -/
theorem fixed_twist_finite_type (s : Seed) (c Ω : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (hΩ : 0 < Ω)
    (htwist : ∀ cell (p : Plane), belongs cell p.1 →
      let g : Geometry := ⟨s,Ω,c,normalFrame,cell⟩
      (radius g p.1 / cosh p.1) * dt (phase g) p > 3) :
    ∃ J : ℕ, ∃ η > (0 : ℝ), ∀ cell (p : Plane), belongs cell p.1 →
      let g : Geometry := ⟨s,Ω,c,normalFrame,cell⟩
      η ≤ ∑ j ∈ Finset.range (J+1), iteratedDeriv j (limitingCurl g p.1) p.2 ^ 2 := by
  obtain ⟨K,hK,hmem⟩ := switchPair_compact s
  let S := {q : Plane | ∀ θ, 3 ≤ Ω + modulation q θ}
  have hS : IsClosed S := by
    simp only [S, Set.setOf_forall]
    apply isClosed_iInter
    intro θ
    have hc := modulation_smooth.continuous.comp
      (show Continuous (fun q : Plane => (q,θ)) by fun_prop)
    exact isClosed_le continuous_const (continuous_const.add hc)
  have hpos : ∀ q ∈ K ∩ S, ∀ θ, 0 < Ω + modulation q θ :=
    fun q hq θ => lt_of_lt_of_le (by norm_num) (hq.2 θ)
  obtain ⟨J,η,hη,hjet⟩ := uniform_slice_order (K ∩ S) (hK.inter_right hS) Ω hpos
  refine ⟨J,η,hη,fun cell p hp => ?_⟩
  let g : Geometry := ⟨s,Ω,c,normalFrame,cell⟩
  have hg : Admissible g.seed g.speed g.c g.E := admissible s hΩ hc hc1
  have hm : switchPair s cell p.1 ∈ S := by
    intro θ
    have ht := phase_dt_lower hg (p.1,θ) (htwist cell (p.1,θ) hp)
    rw [phase_dt] at ht
    exact ht.le
  dsimp only
  rw [limitingCurl_eq]
  exact hjet _ ⟨hmem cell p.1 hp, hm⟩ p.2

end HyperbolicPlane.Profiles.Planar
