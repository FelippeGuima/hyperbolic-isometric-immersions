import Review.RecursionData

/-! On each parallel, the average of the independent normal projections
is the same nonsingular two-dimensional matrix used by the recursion. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Filter Set Topology
open scoped ContDiff Real RealInnerProductSpace Matrix
open HyperbolicPlane.Profiles
open HyperbolicPlane.Profiles.Planar
namespace IndependentInverse.Recursion
variable {c Ω : ℝ} {χ root : ℝ → ℝ} {b L i N : ℕ} {t : ℝ}



abbrev Vec (n : ℕ) := HyperbolicPlane.Profiles.V n
abbrev NormalMat := Matrix (Fin 2) (Fin 2) ℝ
open private liftCLM matVecCLM from Manuscript.Planar.LeadingProfile
open HyperbolicPlane.Profiles.Planar.CollarRecursion
variable {g : Planar.Geometry}

def projection (c t : ℝ) (v u : Ambient) := u - (⟪v,u⟫ / radius c t ^ 2) • v

def matrixMean (g : Planar.Geometry) (t : ℝ) : NormalMat :=
  fun i j => mean (fun θ => Planar.Qnormal g t θ i j)

def lift (g : Planar.Geometry) (t : ℝ) : Vec 2 →L[ℝ] Ambient :=
  toSpace.comp (liftCLM g.E t)

theorem as_dot (v w : Vec 4) : ⟪toSpace v,toSpace w⟫ = dot v w := by
  change ⟪WithLp.toLp 2 v,WithLp.toLp 2 w⟫ = _
  simp [PiLp.inner_apply,dot,mul_comm]

theorem lift_explicit (hg : Planar.Admissible g.seed g.speed g.c g.E) (t : ℝ) (u : Vec 2) :
    lift g t u = WithLp.toLp 2 ![0,0,u 0,u 1] := by
  change WithLp.toLp 2 (liftVec g.E t u) = _
  rw [hg.2.2.2.2]
  apply congrArg (WithLp.toLp 2)
  funext i
  fin_cases i <;> simp [liftVec,normalFrame]

theorem lift_of_normal (hg : Planar.Admissible g.seed g.speed g.c g.E) (t : ℝ)
    {u : Ambient} (hu : u 0 = 0) (hu' : u 1 = 0) : lift g t ![u 2,u 3] = u := by
  rw [lift_explicit hg]
  ext i
  fin_cases i <;> simp [hu,hu']

theorem velocity_normal (hg : Planar.Admissible g.seed g.speed g.c g.E) (t θ : ℝ) :
    Planar.velocity g t θ 0 = 0 ∧ Planar.velocity g t θ 1 = 0 := by
  simp [Planar.velocity,hg.2.2.2.2,liftVec,normalFrame]

theorem proj_model (hg : Planar.Admissible g.seed g.speed g.c g.E) (t θ : ℝ) (u : Vec 2) :
    projection g.c t (toSpace (Planar.velocity g t θ)) (lift g t u) =
      lift g t (Planar.Qnormal g t θ *ᵥ u) := by
  let v := Planar.velocity g t θ
  unfold projection
  change toSpace (liftVec g.E t u) - (⟪toSpace v,toSpace (liftVec g.E t u)⟫ /
    (Real.sqrt (Real.cosh t ^ 2 - g.c^2))^2) • toSpace v =
    toSpace (liftVec g.E t (Planar.Qnormal g t θ *ᵥ u))
  rw [as_dot,← map_smul,← map_sub,Planar.Qnormal,Planar.radius_eq hg,hg.2.2.2.2]
  apply congrArg toSpace
  funext j
  fin_cases j <;> simp [Matrix.mulVec,dotProduct,coordinates,v,Fin.sum_univ_two,
    Fin.sum_univ_four,dot,liftVec,normalFrame,(velocity_normal hg t θ).1,
    (velocity_normal hg t θ).2] <;> ring

theorem q_continuous (hg : Planar.Admissible g.seed g.speed g.c g.E) (t : ℝ) :
    Continuous (fun θ => (Planar.Qnormal g t θ : Fin 2 → Vec 2)) := by
  have hv : Continuous (Planar.velocity g t) :=
    (Planar.CollarRecursion.velocity_smoothProfile (g := g) hg).smooth.continuous.comp
      (f := fun θ : ℝ => (t,θ)) (continuous_const.prodMk continuous_id)
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [Planar.Qnormal,coordinates,dot]
  fun_prop

theorem mean_projection (hg : Planar.Admissible g.seed g.speed g.c g.E) (t : ℝ) (u : Vec 2) :
    average (fun θ => projection g.c t (toSpace (Planar.velocity g t θ)) (lift g t u)) =
      lift g t (matrixMean g t *ᵥ u) := by
  let Q : ℝ → Fin 2 → Vec 2 := Planar.Qnormal g t
  have hQ : Continuous Q := q_continuous hg t
  have hM : mean Q = matrixMean g t := by
    ext i j
    let P : (Fin 2 → Vec 2) →L[ℝ] ℝ := (ContinuousLinearMap.proj j : Vec 2 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj i)
    exact (mean_linear P hQ).symm
  simp only [proj_model hg]
  change mean (fun θ => lift g t (matVecCLM u (Q θ))) = _
  rw [mean_linear (lift g t) (f := fun θ => matVecCLM u (Q θ))
    ((matVecCLM u).continuous.comp hQ),mean_linear (matVecCLM u) hQ,hM]
  rfl

theorem projection_unique (h : fixedData c χ root) (hΩ : 0 < Ω) (ht : onStrip b t)
    {u w : Ambient} (hu : u 0 = 0) (hu' : u 1 = 0) (hw : w 0 = 0) (hw' : w 1 = 0)
    (he : average (fun θ => projection c t (V c χ root Ω b (t,θ)) u) =
      average (fun θ => projection c t (V c χ root Ω b (t,θ)) w)) : u = w := by
  let g := geom h Ω b t
  have hg : Planar.Admissible g.seed g.speed g.c g.E := good h hΩ b t
  let a : Vec 2 := ![u 2,u 3]
  let d : Vec 2 := ![w 2,w 3]
  have ha : lift g t a = u := lift_of_normal hg t hu hu'
  have hd : lift g t d = w := lift_of_normal hg t hw hw'
  have heq : lift g t (matrixMean g t *ᵥ a) = lift g t (matrixMean g t *ᵥ d) := by
    rw [← mean_projection hg,← mean_projection hg,ha,hd]
    simp only [g,velocity_agrees h hΩ ht]
    exact he
  have hinj : Function.Injective (lift g t) := by
    intro x y e
    rw [lift_explicit hg,lift_explicit hg] at e
    funext j
    fin_cases j
    · exact congrArg (fun u : Ambient => u 2) e
    · exact congrArg (fun u : Ambient => u 3) e
  have hi : IsUnit (matrixMean g t) := mean_Qnormal_isUnit_all_switches hg t
  have he' : a = d := by
    have h' := congrArg (fun v => (matrixMean g t)⁻¹ *ᵥ v) (hinj heq)
    simp only [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hi),
      Matrix.one_mulVec] at h'
    exact h'
  exact ha.symm.trans ((congrArg (lift g t) he').trans hd)

end IndependentInverse.Recursion
