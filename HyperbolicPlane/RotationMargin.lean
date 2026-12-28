import HyperbolicPlane.NormalRotation

/-! The uniform transverse margin in (5.3), for the same parameters on every cell. -/
noncomputable section
open Real
open scoped ContDiff Matrix
namespace HyperbolicPlane.Profiles

/-- Normal part in the plane orthogonal to the two tangent columns. -/
def tangentResidual (y u w : V 4) : V 4 := w-dualCombination y u (dot y w) (dot u w)

theorem tangentResidual_pair {y u e : V 4} (hy : dot e y = 0) (hu : dot e u = 0) (w : V 4) :
    dot e (tangentResidual y u w) = dot e w := by
  change e ⬝ᵥ (w-dualCombination y u (dot y w) (dot u w)) = _
  rw [dotProduct_sub]
  have hh (a b : ℝ) : dot e (a • y + b • u) = 0 := by
    change e ⬝ᵥ (a • y + b • u) = _
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul]
    change a*dot e y+b*dot e u=0
    rw [hy,hu]; ring
  change dot e w-dot e (_ • y+_ • u) = _
  simp [hh]

theorem tangentResidual_normal {y u e : V 4} (hy : dot e y = 0) (hu : dot e u = 0) (r : ℝ) :
    tangentResidual y u (r • e) = r • e := by
  have hm (w : V 4) : dot w (r • e) = r*dot e w := by
    rw [show dot w (r • e) = r*dot w e from dotProduct_smul ..,show dot w e = dot e w from dotProduct_comm w e]
  have hz : (![(0:ℝ),0] : V 2) = 0 := by ext i; fin_cases i <;> rfl
  simp [tangentResidual,hm,hy,hu,dualCombination,hz]

/-- Both identities of (5.3) after applying the model normal projection. -/
theorem projected_rotation (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (cell : Cell) (t θ : ℝ) :
    let G := inCell g cell
    let y := seedY g.seed g.c t
    let u := modelTangent g cell (t,θ)
    let e := angularPerp G t θ
    let ac := cosh (cellMidpoint cell)
    tangentResidual y u (deriv (fun z => modelTangent g cell (t,z)) θ) =
      (radius G t/ac*deriv (totalPhase G t) θ) • e ∧
    dot e (tangentResidual y u (deriv (fun z => modelTangent g cell (z,θ)) t)) =
      radius G t/ac*deriv (fun z => totalPhase G z θ) t + dot e (deriv (splitD G) t)/ac := by
  have H := angularPerp_model_pairings g hg cell (t,θ)
  constructor
  · rw [modelTangent_angle_deriv,tangentResidual_normal H.2.1 H.2.2.1]
  · rw [tangentResidual_pair H.2.1 H.2.2.1,modelTangent_time_pair g hg]

theorem normalized_radius_lower (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (cell : Cell)
    (t : ℝ) (ht : belongs cell t) : 1/8 ≤ radius g t/cosh (cellMidpoint cell) := by
  have h := projected_split_pythagoras (g := g) hg.2.2.2.1 t
  have hp : 0 ≤ dot (projectedV g t) (projectedV g t) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hsmall : g.c^2 ≤ (1/2:ℝ)^2 := pow_le_pow_left₀ hg.2.1.le hg.2.2.1.le 2
  have hcos : 1 ≤ cosh t^2 := one_le_pow₀ (one_le_cosh t)
  have hr : 0 < radius g t := (hg.2.2.2.2 t).1
  have he : radius g t^2 = cosh t^2-dot (splitD g t) (splitD g t) := sq_sqrt (sqrt_pos.mp hr).le
  have hhalf : cosh t/2 ≤ radius g t := (sq_le_sq₀ (by positivity) hr.le).mp (by nlinarith only [h,hp,hsmall,hcos,he])
  rw [le_div_iff₀ (cosh_pos _)]
  linarith only [cell_cosh_comparable cell (belongs_cellMidpoint cell) ht,hhalf]

private theorem splitD_deriv_bound (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) :
    ∃ B > (0:ℝ), ∀ t, ‖deriv (splitD g) t‖ ≤ B := by
  have hf := parallel_frame_growth g.seed hg.2.1 hg.2.2.2.1
  have hp := (ProfileGrowth.coord hf (ProfileGrowth.const (g.c • e₁))).lift hf
  have hD : ProfileGrowth 0 (fun _ (p : Plane) => splitD g p.1) := (ProfileGrowth.const _).sub hp
  have hI : ContDiff ℝ ∞ (fun t : ℝ => (t,(0:ℝ))) := contDiff_id.prodMk contDiff_const
  have hs := (hD.smooth .center).comp hI
  change ContDiff ℝ ∞ (splitD g) at hs
  obtain ⟨B,hB,H⟩ := hD.mixed 1 0
  refine ⟨B,hB,fun t => ?_⟩
  have he := H (cellAt t) (t,0) (cellAt_spec t)
  rw [mixedD_timeLift hs 1 0] at he
  simpa using he

/-- One translation and one twist work for every time and angle at the prescribed margin. -/
theorem normal_rotation_margin (s : Seed) (frames : FrameChoice s) :
    ∃ c > (0:ℝ), c ≤ 1/8 ∧ ∀ M : ℝ, ∃ speed : ℝ, Admissible s speed c (frames.frameAt c) ∧
      ∀ cell t, belongs cell t → ∀ θ,
        let g : Geometry := ⟨s,speed,c,frames.frameAt c,cell⟩
        M ≤ dot (angularPerp g t θ) (tangentResidual (seedY s c t) (modelTangent g cell (t,θ))
          (deriv (fun u => modelTangent g cell (u,θ)) t)) := by
  obtain ⟨c,hc,hc',H⟩ := twist_selection s frames
  let G : Geometry := ⟨s,1,c,frames.frameAt c,.center⟩
  obtain ⟨B,hB,HB⟩ := splitD_deriv_bound G (admissible_small_translation s frames hc hc' zero_lt_one)
  refine ⟨c,hc,hc',fun M => ?_⟩
  obtain ⟨speed,hg,Hspeed⟩ := H (8*(|M|+4*B))
  refine ⟨speed,hg,fun cell t ht θ => ?_⟩
  let g : Geometry := ⟨s,speed,c,frames.frameAt c,cell⟩
  let e := angularPerp g t θ
  let ac := cosh (cellMidpoint cell)
  have he : dot e e = 1 := (angularPerp_model_pairings g hg cell (t,θ)).1
  have hn : ‖e‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
    have h := Finset.single_le_sum (f := fun j => e j*e j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    change _ ≤ dot e e at h
    rw [he] at h
    change |e i| ≤ 1; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (e i-1),sq_nonneg (e i+1)]
  have hD : ‖deriv (splitD g) t‖ ≤ B := HB t
  have hz : |dot e (deriv (splitD g) t)| ≤ 4*B := (dot_norm_bound ..).trans
    (by nlinarith only [mul_le_mul hn hD (norm_nonneg _) zero_le_one])
  have hq : -(4*B) ≤ dot e (deriv (splitD g) t)/ac := by
    rw [le_div_iff₀ (cosh_pos _)]
    have h := mul_le_mul_of_nonpos_left (one_le_cosh (cellMidpoint cell)) (by linarith : -(4*B) ≤ 0)
    exact (h.trans (by simpa using (abs_le.mp hz).1))
  have hl := mul_le_mul (normalized_radius_lower g hg cell t ht) (Hspeed cell t ht θ)
    (by positivity) (div_nonneg (sqrt_nonneg _) (cosh_pos _).le : 0 ≤ radius g t / ac)
  apply le_trans ?_ ((projected_rotation g hg cell t θ).2.symm.le)
  change M ≤ radius g t/ac*deriv (fun z => totalPhase g z θ) t + dot e (deriv (splitD g) t)/ac
  change 1/8*(8*(|M|+4*B)) ≤ radius g t/ac*deriv (fun z => totalPhase g z θ) t at hl
  linarith only [hl,hq,le_abs_self M]

end HyperbolicPlane.Profiles
