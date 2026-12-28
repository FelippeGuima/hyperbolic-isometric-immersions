import HyperbolicSpace.Definitions
import Manuscript.Planar.Scale

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! Stability of the determinant and the last cofactor row, uniformly in the cells. -/
noncomputable section
open Filter Real
open scoped ContDiff Topology
namespace HyperbolicPlane.Profiles.Planar

private theorem frame_entry_smooth (i j : Fin 4) :
    ContDiff ℝ ∞ (fun q => observationFrame q i j) := by
  fin_cases j <;> unfold observationFrame <;> simp [Matrix.transpose_apply] <;> fun_prop

private theorem determinant_smooth (M : CramerInput → Matrix (Fin 4) (Fin 4) ℝ)
    (hm : ∀ i j, ContDiff ℝ ∞ (fun q => M q i j)) :
    ContDiff ℝ ∞ (fun q => (M q).det) := by
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hm (σ i) i)

private theorem row_smooth :
    ContDiff ℝ ∞ (fun q => WithLp.toLp 2 ((observationFrame q).adjugate 3)) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.contDiff.comp
    (f := fun q => (observationFrame q).adjugate 3)
  apply contDiff_pi.mpr
  intro j
  simp only [Matrix.adjugate_apply]
  apply determinant_smooth
  intro k m
  by_cases hk : k=j
  · subst k; simp only [Matrix.updateRow_self]; exact contDiff_const
  · simpa [Matrix.updateRow_ne hk] using frame_entry_smooth k m

private theorem col_smooth :
    ContDiff ℝ ∞ (fun q : CramerInput => WithLp.toLp 2 q.1.1.2) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.contDiff.comp
    (f := fun q : CramerInput => q.1.1.2) (by fun_prop)

theorem cell_ratio_bounds (c : Cell) (p : Plane) (hp : belongs c p.1) :
    1/4 ≤ cosh p.1 / cosh (cellMidpoint c) ∧ cosh p.1 / cosh (cellMidpoint c) ≤ 4 := by
  rw [le_div_iff₀ (cosh_pos _),div_le_iff₀ (cosh_pos _)]
  exact ⟨by linarith only [cell_cosh_comparable c (belongs_cellMidpoint c) hp],
    cell_cosh_comparable c hp (belongs_cellMidpoint c)⟩

theorem leadingMargin_pos (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) :
    0 < leadingMargin g := by
  have hc : 0 < 1-g.c^2 := by nlinarith only [hg.2.1,hg.2.2.1]
  unfold leadingMargin
  positivity

theorem leadingMargin_le (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (c : Cell) (p : Plane) (hp : belongs c p.1)
    (ht : (radius (inCell g c) p.1 / cosh p.1) * dt (phase (inCell g c)) p > 3) :
    leadingMargin g ≤ |(observationFrame (limitData g c p)).det| := by
  rw [limitData,model_det _ (cosh_pos _) p,abs_mul,abs_of_pos (div_pos (cosh_pos _) (cosh_pos _))]
  have h := mul_le_mul (cell_ratio_bounds c p hp).1
    (referenceRows_det_lower (g := inCell g c) hg p ht) (by positivity)
      (div_pos (cosh_pos _) (cosh_pos _)).le
  convert h using 1
  unfold leadingMargin inCell
  dsimp
  ring

theorem row_perturbation {α r R r' d d' : ℝ} (ha : 0 < α) (hR : 0 < R)
    (hR' : R ≤ 4) (hd : α ≤ |d|) (hr : 3 * R * r ≤ |d|)
    (hd' : dist d' d < α/8) (hr' : r' - r < α/64) :
    α/2 < |d'| ∧ 2 * R * r' < |d'| := by
  have ht : |d| < α/8 + |d'| := by
    rw [dist_comm, Real.dist_eq] at hd'
    linarith only [abs_sub_abs_le_abs_sub d d',hd']
  have he := mul_lt_mul_of_pos_left hr' hR
  constructor
  · linarith
  · linarith only [he,hd,hr,ha,ht,mul_le_mul_of_nonneg_right hR' ha.le]

theorem stable_rows {f : ℕ → Cell → Plane → CramerInput} {b : Cell → Plane → CramerInput}
    (H : ProfileJetLimit f b) {α : ℝ} (ha : 0 < α)
    (hdet : ∀ c (p : Plane), belongs c p.1 → α ≤ |(observationFrame (b c p)).det|)
    (hrow : ∀ c (p : Plane), belongs c p.1 →
      3 * (cosh p.1 / cosh (cellMidpoint c)) *
        ‖WithLp.toLp 2 ((observationFrame (b c p)).adjugate 3)‖ ≤ |(observationFrame (b c p)).det|) :
    ∃ B > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ c (p : Plane), belongs c p.1 →
      let q := f n c p
      α/2 < |(observationFrame q).det| ∧ ‖WithLp.toLp 2 q.1.1.2‖ ≤ B ∧
        2 * (cosh p.1 / cosh (cellMidpoint c)) *
         ‖WithLp.toLp 2 ((observationFrame q).adjugate 3)‖ < |(observationFrame q).det| := by
  have hd := H.observe _ (determinant_smooth _ frame_entry_smooth)
  have hr := H.observe _ row_smooth
  have hc := H.observe _ col_smooth
  obtain ⟨B,hB⟩ := hc.bounded.jets []
  refine ⟨|B|+1,by positivity,?_⟩
  filter_upwards [hd.close [] (α/8) (by positivity),hr.close [] (α/64) (by positivity),
    hc.close [] 1 zero_lt_one] with n hn hn' hn''
  intro c p hp
  obtain ⟨ha',hr'⟩ := row_perturbation ha (div_pos (cosh_pos _) (cosh_pos _))
    (cell_ratio_bounds c p hp).2 (hdet c p hp) (hrow c p hp) (hn c p hp)
    (lt_of_le_of_lt (norm_sub_norm_le _ _) (by rw [← dist_eq_norm]; exact hn' c p hp))
  refine ⟨ha',?_,hr'⟩
  have h₁ := hB c p hp
  have h₂ := hn'' c p hp
  simp only [Function.comp_apply, orderedJet,dist_eq_norm] at h₁ h₂
  linarith only [h₁,h₂,le_abs_self B,norm_sub_norm_le (WithLp.toLp 2 (f n c p).1.1.2)
    (WithLp.toLp 2 (b c p).1.1.2)]

end HyperbolicPlane.Profiles.Planar
