import HyperbolicPlane.FrameGrowth
import HyperbolicPlane.TubeAngle

/-! A quantitative inverse for the four unperturbed tube columns in §4. -/
noncomputable section
open scoped ContDiff Matrix
namespace HyperbolicPlane.Profiles

/-- Linear part of the limiting tube map, in the component coordinates of its parameter. -/
def tubeColumns (s : Seed) (c : ℝ) (E : Frame) (t : ℝ) (v : V 4) : V 4 :=
  v 0 • seedY s c t + v 1 • (c • e₁) + liftVec E t ![v 2,v 3]

private def crossArea (Y C Z : V 4) := dot Y Y * dot C Z - dot Y C * dot Y Z

private def dualTime (Y C Z : V 4) := dot C Z • Y - dot Y Z • C
private def dualTranslation (Y C : V 4) := dot Y Y • C - dot Y C • Y

private def coframe (Y C Z : V 4) (E : Fin 2 → V 4) : Fin 4 → V 4 :=
  ![dualTime Y C Z, dualTranslation Y C,
    crossArea Y C Z • E 0 - dot (E 0) Z • dualTranslation Y C,
    crossArea Y C Z • E 1 - dot (E 1) Z • dualTranslation Y C]

private theorem seed_crossArea_lower (s : Seed) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    c*s.p₀/(1+t^2) ≤ crossArea (seedY s c t) (deriv (seedY s c) t) (c • e₁) := by
  let Y := seedY s c t
  let C := deriv (seedY s c) t
  have hp : 0 < dot Y Y := by rw [show dot Y Y = _ from seedY_self s c t]; positivity
  have h := perpendicularCurvature_lower s c t
  change s.p₀/(1+t^2)/dot Y Y ≤ C 0 - dot Y C/dot Y Y * Y 0 at h
  have h' := (div_le_iff₀ hp).mp h
  have he : (C 0-dot Y C/dot Y Y *Y 0)*dot Y Y = C 0*dot Y Y-dot Y C*Y 0 := by field_simp
  rw [he] at h'
  have hZ (v : V 4) : dot v (c • e₁) = c*v 0 := by simp [dot,e₁,Fin.sum_univ_four,mul_comm]
  change c*s.p₀/(1+t^2) ≤ crossArea Y C (c • e₁)
  rw [crossArea,hZ,hZ]
  rw [mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left h' hc.le]

theorem dot_norm_bound (v w : V 4) : ‖dot v w‖ ≤ 4*‖v‖*‖w‖ := by
  calc
    _ ≤ ∑ i, ‖v i*w i‖ := norm_sum_le .. 
    _ ≤ ∑ _ : Fin 4, ‖v‖*‖w‖ := Finset.sum_le_sum fun i _ => by
      rw [norm_mul]
      exact mul_le_mul (norm_le_pi_norm v i) (norm_le_pi_norm w i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

private theorem coframe_identity (s : Seed) {c : ℝ} {E : Frame} (hf : ParallelFrame s c E)
    (t : ℝ) (v : V 4) (i : Fin 4) :
    let Y := seedY s c t
    let C := deriv (seedY s c) t
    let Z := c • e₁
    dot (coframe Y C Z (E t) i) (tubeColumns s c E t v) = crossArea Y C Z * v i := by
  let Y := seedY s c t
  let C := deriv (seedY s c) t
  let Z := c • e₁
  let X := tubeColumns s c E t v
  have hadd (a b d : V 4) : dot a (b+d) = dot a b + dot a d := dotProduct_add ..
  have hsm (a b : V 4) (r : ℝ) : dot a (r • b) = r*dot a b := dotProduct_smul ..
  have hsm' (a b : V 4) (r : ℝ) : dot (r • a) b = r*dot a b := smul_dotProduct ..
  have hsub (a b d : V 4) : dot (a-b) d = dot a d-dot b d := sub_dotProduct ..
  have hy (i : Fin 2) : dot Y (E t i) = 0 := (dotProduct_comm ..).trans (hf.2 t i i).2.1
  have hC (i : Fin 2) : dot C (E t i) = 0 := (dotProduct_comm ..).trans (hf.2 t i i).2.2.1
  have hx (a : V 4) : dot a X = v 0*dot a Y + v 1*dot a Z + (v 2*dot a (E t 0)+v 3*dot a (E t 1)) := by
    simp [X,tubeColumns,liftVec,hadd,hsm,Y,Z]
  have he : dot (dualTranslation Y C) X = crossArea Y C Z * v 1 := by
    rw [dualTranslation,hsub,hsm',hsm',hx,hx]
    simp only [hy,hC]
    rw [show dot C Y = dot Y C from dotProduct_comm ..]
    unfold crossArea; ring
  change dot (coframe Y C Z (E t) i) X = crossArea Y C Z*v i
  fin_cases i
  · change dot (dualTime Y C Z) X = crossArea Y C Z*v 0
    rw [dualTime,hsub,hsm',hsm',hx,hx]
    simp only [hy,hC]
    rw [show dot C Y = dot Y C from dotProduct_comm ..]
    unfold crossArea; ring
  · exact he
  · change dot (crossArea Y C Z • E t 0-dot (E t 0) Z • dualTranslation Y C) X = _
    rw [hsub,hsm',hsm',he,hx]
    simp [(hf.2 t 0 0).2.1,(hf.2 t 0 0).1,(hf.2 t 0 1).1,Y]; ring
  · change dot (crossArea Y C Z • E t 1-dot (E t 1) Z • dualTranslation Y C) X = _
    rw [hsub,hsm',hsm',he,hx]
    simp [(hf.2 t 1 1).2.1,(hf.2 t 1 0).1,(hf.2 t 1 1).1,Y]; ring

private theorem coframe_growth (s : Seed) {c : ℝ} {E : Frame} (hc : 0 < c) (hf : ParallelFrame s c E)
    (i : Fin 4) : ProfileGrowth 0 (fun _ (p : Plane) =>
      coframe (seedY s c p.1) (deriv (seedY s c) p.1) (c • e₁) (E p.1) i) := by
  let Y := fun (_ : Cell) (p : Plane) => seedY s c p.1
  let C := fun (_ : Cell) (p : Plane) => deriv (seedY s c) p.1
  let Z := fun (_ : Cell) (_ : Plane) => c • e₁
  have hY : ProfileGrowth 0 Y := by simpa [Y] using seed_time_profile s c 0
  have hC : ProfileGrowth 0 C := by simpa [C] using seed_time_profile s c 1
  have hZ : ProfileGrowth 0 Z := ProfileGrowth.const _
  have hE := parallel_frame_growth s hc hf
  have hT := ((hC.dot hZ).smul hY).sub ((hY.dot hZ).smul hC)
  have hX := ((hY.dot hY).smul hC).sub ((hY.dot hC).smul hY)
  have hA := ((hY.dot hY).mul (hC.dot hZ)).sub ((hY.dot hC).mul (hY.dot hZ))
  fin_cases i
  · exact hT
  · exact hX
  · exact (hA.smul (hE 0)).sub (((hE 0).dot hZ).smul hX)
  · exact (hA.smul (hE 1)).sub (((hE 1).dot hZ).smul hX)

/-- The four limiting columns have least expansion bounded below by a positive multiple
of μ(t). Pairing with the four coframe rows avoids a choice of singular vectors. -/
theorem tubeColumns_lower (s : Seed) {c : ℝ} {E : Frame} (hc : 0 < c) (hf : ParallelFrame s c E) :
    ∃ B > (0:ℝ), ∀ (t : ℝ) (v : V 4),
      ‖v‖ ≤ B*(1+t^2)*‖tubeColumns s c E t v‖ := by
  let rows := fun t => coframe (seedY s c t) (deriv (seedY s c) t) (c • e₁) (E t)
  have hrow (i : Fin 4) : ∃ B > (0:ℝ), ∀ t, ‖rows t i‖ ≤ B := by
    obtain ⟨B,hB,hh⟩ := (coframe_growth s hc hf i).jets []
    exact ⟨B,hB,fun t => by simpa [orderedJet,rows] using hh (cellAt t) (t,0) (cellAt_spec t)⟩
  choose A ha h using hrow
  let M := ∑ i, A i
  have hM : 0 < M := Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty
  refine ⟨4*M/(c*s.p₀),div_pos (mul_pos (by norm_num) hM) (mul_pos hc s.p_pos),fun t v => ?_⟩
  let δ := crossArea (seedY s c t) (deriv (seedY s c) t) (c • e₁)
  let X := tubeColumns s c E t v
  have hδ : c*s.p₀/(1+t^2) ≤ δ := seed_crossArea_lower s hc t
  have hp : 0 < c*s.p₀ := mul_pos hc s.p_pos
  have ht : 0 < 1+t^2 := by positivity
  have hpos := (div_pos hp ht).trans_le hδ
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have hb := dot_norm_bound (rows t i) X
  rw [show dot (rows t i) X = δ*v i from coframe_identity s hf t v i,norm_mul,
    show ‖δ‖ = δ from abs_of_pos hpos] at hb
  have hu := (h i t).trans (Finset.single_le_sum (f := A) (fun j _ => (ha j).le) (Finset.mem_univ i))
  have hh : (c*s.p₀/(1+t^2))*‖v i‖ ≤ 4*M*‖X‖ := (mul_le_mul_of_nonneg_right hδ (norm_nonneg _)).trans
    (hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by norm_num)) (norm_nonneg _)))
  calc
    ‖v i‖ ≤ (4*M*‖X‖)/(c*s.p₀/(1+t^2)) := (le_div_iff₀ (div_pos hp ht)).mpr ((mul_comm ..).trans_le hh)
    _ = _ := by change _ = 4*M/(c*s.p₀)*(1+t^2)*‖X‖; rw [div_div_eq_mul_div]; ring

end HyperbolicPlane.Profiles
