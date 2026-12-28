import HyperbolicPlane.RecursiveGrowth

/-! The normalized projector gains exactly one power of cosh(t) in the oscillation solve. -/
noncomputable section
open scoped ContDiff Matrix
namespace HyperbolicPlane.Profiles
open CollarRecursion

private theorem growth_neg_half {d : ℤ} {f : Cell → Plane → ℝ} (hf : ProfileGrowth d f) :
    ProfileGrowth d (fun cell p => -f cell p / 2) := by
  convert hf.const_smul (-(2:ℝ)⁻¹) using 1
  funext c p; change -f c p/2 = -(2:ℝ)⁻¹ * f c p; ring

private theorem time_deriv_eq_dt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Plane → E} (hF : ContDiff ℝ ∞ F) (t u : ℝ) :
    deriv (fun s => F (s,u)) t = dt F (t,u) :=
  ((hF.differentiable (by simp) (t,u)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t u))).deriv

private theorem tangent_growth (g : Geometry) (B : LeadingGrowth g) (i : ℕ) (hi : 1 ≤ i)
    (a : Cell → Coefficients) (H : RecursiveGrowth a i i)
    (D : ∀ cell, OscillationData Set.univ (inCell g cell) (a cell) i) :
    ProfileGrowth (3*(i:ℤ)+1) (fun cell => T (inCell g cell) (a cell) i) := by
  let G := inCell g
  let Hf := fun cell => h (G cell) (a cell) i
  let P := fun cell (p : Plane) => primitive (fun u => Hf cell (p.1,u)) p.2
  let K := fun cell => k₀ (a cell) i
  have hh : ProfileGrowth (3*(i:ℤ)) Hf := by
    exact (((B.full.dot (H.slowVelocity i hi le_rfl le_rfl)).mono (by omega)).neg).sub (H.tx i (by omega) le_rfl)
  have hP : ProfileGrowth (3*(i:ℤ)) P :=
    hh.primitive (fun cell t => ((D cell).mixed t trivial).periodic) (fun cell t => (D cell).mixedMean t trivial)
  have hT := (H.tt (i+1) le_rfl le_rfl).mono (show 3*((i+1:ℕ):ℤ)-2 ≤ 3*(i:ℤ)+1 by omega)
  have hK : ProfileGrowth (3*(i:ℤ)+1) K := growth_neg_half (hT.sub hT.mean)
  have hd : ProfileGrowth (3*(i:ℤ)+1) (fun cell (p : Plane) =>
      deriv (fun t => P cell (t,p.2)) p.1) := by
    have he (cell : Cell) (p : Plane) := time_deriv_eq_dt (hP.smooth cell) p.1 p.2
    simp only [he]
    exact (hP.derivAxis 0).mono (by omega)
  exact ProfileGrowth.dual (u := fun _ (p : Plane) => seedY g.seed g.c p.1)
    (v := fun _ (p : Plane) => deriv (seedY g.seed g.c) p.1)
    B.curvatureDual (hP.mono (by omega)) (hd.sub hK)

/-- The three component bounds for the new tangent field, normal integrand and oscillation
after installing m_i. The hypotheses here use only already known degrees and angular centering. -/
theorem nextOscillation_growth (g : Geometry) (B : LeadingGrowth g) (i : ℕ) (hi : 1 ≤ i)
    (a : Cell → Coefficients) (H : RecursiveGrowth a i i)
    (D : ∀ cell, OscillationData Set.univ (inCell g cell) (a cell) i) :
    ProfileGrowth (3*(i:ℤ)+1) (fun cell => nextOscillation (inCell g cell) (a cell) i) := by
  let G := inCell g
  let n : ℤ := 3*i
  let T' := fun cell => T (G cell) (a cell) i
  let q' := fun cell => q (G cell) (a cell) i
  let s := fun cell => scaled (G cell) (a cell) i
  let J' := fun cell => J (G cell) (a cell) i
  have hT : ProfileGrowth (n+1) T' := tangent_growth g B i hi a H D
  have hq : ProfileGrowth (n+2) q' :=
    (growth_neg_half (H.xx i le_rfl)).sub ((B.full.dot (hT.derivAxis 1)).mono (by omega))
  have hs : ProfileGrowth (n+1) s := by
    have hh := (((hq.mul B.inverseRadiusSq).smul B.velocity).mono (show n+2+(-2)+1 ≤ n+1 by omega))
    simpa only [s,scaled,q',div_eq_mul_inv,Pi.mul_apply] using hh
  have hcoords := hs.mean.coord B.frame
  let M : Cell → Plane → Matrix (Fin 2) (Fin 2) ℝ := fun cell p => (averagedProjector (G cell) p.1)⁻¹
  have hw := ProfileGrowth.matVec (M := M) B.inverseMean hcoords
  have hproj := ProfileGrowth.matVec (M := fun cell (p : Plane) => Qnormal (G cell) p.1 p.2) B.projector hw
  have hJ : ProfileGrowth (n+1) J' := by
    have hL := hproj.lift B.frame
    simp only [zero_add] at hL
    exact hs.sub hL
  exact hT.add (hJ.primitive (fun cell t => ((D cell).normal t trivial).periodic)
    (fun cell t => (D cell).normalMean t trivial))

end HyperbolicPlane.Profiles
