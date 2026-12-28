import Manuscript.Relative.Flat
import Manuscript.Torus.Space

/-! # Periodic extension by zero of flat scalar fields

Place the wrapped interval symmetrically around the strip midpoint, so
the cut in the periodic representative lies strictly inside a zero region. -/

noncomputable section
open Set
open scoped ContDiff
namespace Manuscript.Relative

variable {a b : ℝ}

theorem flatFields_flat (f : flatFields a b) : flat a b f.val :=
  (mem_flatFields.mp f.property).2

theorem flatFields_zeroExtend (f : flatFields a b) : zeroExtend a b f.val = f.val := by
  funext p
  by_cases hp : p ∈ strip a b
  · exact zeroExtend_eq _ hp
  · exact (zeroExtend_eq_zero _ hp).trans (scalar_zero (flatInclusion a b f) p hp).symm

theorem flatFields_smooth (h : a < b) (f : flatFields a b) : ContDiff ℝ ∞ f.val := by
  have hs := zeroExtend_smooth h ((flatGrading h).smooth f) (flatFields_flat f)
  rwa [flatFields_zeroExtend] at hs

theorem flatFields_vanish (h : a < b) (f : flatFields a b) (p : Plane)
    (hp : p.1 ≤ a ∨ b ≤ p.1) : f.val p = 0 := by
  have hz := zeroExtend_jet_zero h ((flatGrading h).smooth f) (flatFields_flat f) 0 hp
  rw [flatFields_zeroExtend] at hz
  exact norm_eq_zero.mp (by rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ), hz, norm_zero])

theorem flatFields_bound (h : a < b) (f : flatFields a b) {i k : ℕ} (hi : i ≤ k)
    (p : Plane) : ‖iteratedFDeriv ℝ i f.val p‖ ≤ (flatGrading h).norm k f := by
  by_cases hp : p ∈ strip a b
  · rw [← iteratedFDerivWithin_eq_iteratedFDeriv (strip_uniqueDiff h)
      (contDiff_infty.mp (flatFields_smooth h f) i).contDiffAt hp]
    exact ((flatGrading h).bound k f).2 i hi _ hp
  · have hp' : p.1 ≤ a ∨ b ≤ p.1 := by
      by_contra! hh
      exact hp ⟨hh.1.le,hh.2.le⟩
    have hz := zeroExtend_jet_zero h ((flatGrading h).smooth f) (flatFields_flat f) i hp'
    rw [flatFields_zeroExtend] at hz
    rw [hz,norm_zero]
    exact apply_nonneg _ _

private def center (a b : ℝ) : Plane := ((a+b)/2,0)

private theorem support_centered (h : a < b) (f : flatFields a b) (p : Plane)
    (hp : 3*(b-a)/4 ≤ |p.1|) : f.val (p + center a b) = 0 := by
  apply flatFields_vanish h
  rw [Prod.fst_add,center]
  dsimp
  rcases le_abs.mp hp with h' | h'
  · right; linarith
  · left; linarith

private def wrapped (h : a < b) (f : flatFields a b) (p : Plane) : ℝ :=
  Seeley.periodize (sub_pos.mpr h) (fun q => f.val (q + center a b)) (p - center a b)

private theorem wrapped_smooth (h : a < b) (f : flatFields a b) :
    Torus.Smooth (2*(b-a)) (wrapped h f) := by
  refine ⟨?_,?_,?_⟩
  · have hs := Seeley.periodize_smooth (sub_pos.mpr h)
      ((flatFields_smooth h f).comp (contDiff_id.add (contDiff_const (c := center a b))))
      (support_centered h f)
    exact hs.comp (contDiff_id.sub contDiff_const)
  · intro p
    unfold wrapped
    have he : (p.1 + 2*(b-a),p.2) - center a b =
        ((p - center a b).1 + 2*(b-a),(p - center a b).2) := by
      ext <;> simp
      ring
    rw [he, Seeley.periodize_add]
  · intro p
    let q := (toIcoMod (show 0 < 2*(b-a) by linarith) (-(b-a)) (p-center a b).1,
      (p-center a b).2) + center a b
    have he : f.val (q.1,q.2+2*Real.pi) = f.val q := by
      by_cases hq : q ∈ strip a b
      · exact (scalar_smooth (flatInclusion a b f)).2 q hq
      · have hv (u : Plane) (hu : u ∉ strip a b) : f.val u = 0 :=
          scalar_zero (flatInclusion a b f) u hu
        rw [hv _ hq,hv _ (show (q.1,q.2+2*Real.pi) ∉ strip a b from hq)]
    simpa [wrapped,Seeley.periodize,q,center,Prod.mk_add_mk] using he

def flatInsert (h : a < b) : flatFields a b →ₗ[ℝ] Torus.space (2*(b-a)) where
  toFun f := ⟨wrapped h f,wrapped_smooth h f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem flatInsert_near (h : a < b) (f : flatFields a b) (p : Plane)
    (hp : |p.1 - (a+b)/2| < 5*(b-a)/4) : (flatInsert h f).val p = f.val p := by
  change wrapped h f p = _
  rw [wrapped,Seeley.periodize_inside (sub_pos.mpr h) (support_centered h f) _ hp]
  rw [sub_add_cancel]

theorem flatInsert_eq (h : a < b) (f : flatFields a b) :
    EqOn (flatInsert h f).val f.val (strip a b) := by
  intro p hp
  exact flatInsert_near h f p (abs_lt.mpr ⟨by linarith [hp.1],by linarith [hp.2]⟩)

theorem flatInsert_other (h : a < b) (f : flatFields a b) :
    EqOn (flatInsert h f).val 0 (strip b (b+(b-a))) := by
  intro p hp
  change (flatInsert h f).val p = 0
  rcases le_total p.1 (b+(b-a)/2) with ht | ht
  · rw [flatInsert_near h f p (abs_lt.mpr ⟨by linarith [hp.1],by linarith⟩)]
    exact flatFields_vanish h f p (.inr hp.1)
  · let q := (p.1-2*(b-a),p.2)
    have he := (wrapped_smooth h f).2.1 q
    have hpq : (q.1+2*(b-a),q.2) = p := by simp [q]
    rw [hpq] at he
    change (flatInsert h f).val p = (flatInsert h f).val q at he
    rw [he,flatInsert_near h f q (by
      unfold q; dsimp; exact abs_lt.mpr ⟨by linarith,by linarith [hp.2]⟩)]
    exact flatFields_vanish h f q (.inl (by unfold q; dsimp; linarith [hp.2]))

theorem flatInsert_bound (h : a < b) (hL : 0 < 2*(b-a)) (k : ℕ) (f : flatFields a b) :
    (Torus.grading hL).norm k (flatInsert h f) ≤ (flatGrading h).norm k f := by
  refine Grading.upper.le ⟨apply_nonneg _ _,fun i hi p _ => ?_⟩
  rw [iteratedFDerivWithin_univ]
  change ‖iteratedFDeriv ℝ i (fun x => Seeley.periodize (sub_pos.mpr h)
    (fun q => f.val (q + center a b)) (x - center a b)) p‖ ≤ _
  rw [iteratedFDeriv_comp_sub]
  apply Seeley.periodize_bound (sub_pos.mpr h) (support_centered h f)
  intro q
  rw [iteratedFDeriv_comp_add_right]
  exact flatFields_bound h f hi _

end Manuscript.Relative
