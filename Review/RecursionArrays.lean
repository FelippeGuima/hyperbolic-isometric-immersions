import Review.RecursionNormal

/-! The actual signed, recursively constructed arrays in the
independent convention. The array is independent of the frequency N.
Every derivative uses the germ of the selected cell. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Filter Set Topology
open scoped ContDiff Real RealInnerProductSpace Matrix
open HyperbolicPlane.Profiles
open HyperbolicPlane.Profiles.Planar
namespace IndependentInverse.Recursion
variable {c Ω : ℝ} {χ root : ℝ → ℝ} {b L i N : ℕ} {t : ℝ}



open Planar.CollarRecursion
open private final_pairings final_slow_mean from Manuscript.Planar.MetricCancellation

def array (h : fixedData c χ root) (Ω : ℝ) (L b : ℕ) : Profiles where
  m := (convertExpansion (constructed (seed h) Ω c normalFrame) L 1).m (index b)
  U := (convertExpansion (constructed (seed h) Ω c normalFrame) L 1).U (index b)

theorem array_deriv (h : fixedData c χ root) (hΩ : 0 < Ω)
    (L i : ℕ) (ht : onStrip b t) (θ : ℝ) (v : Plane) :
    fderiv ℝ ((array h Ω L b).U i) (t,θ) v =
      toSpace (fderiv ℝ ((Planar.coefficients (geom h Ω b t) L).U i) (t,θ) v) := by
  let g := geom h Ω b t
  have H : (array h Ω L b).U i =ᶠ[𝓝 (t,θ)]
      toSpace ∘ (Planar.coefficients g L).U i :=
    convert_U_germ (constructed (seed h) Ω c normalFrame) L 1 i (on_index ht) θ
  have hd := ((coefficients_regular (g := g) (good h hΩ b t) L).osc i).smooth
  rw [H.fderiv_eq,(toSpace.hasFDerivAt.comp (t,θ) ((hd.differentiable (by simp) (t,θ)).hasFDerivAt)).fderiv]
  rfl

theorem Dt_array (h : fixedData c χ root) (hΩ : 0 < Ω)
    (L i : ℕ) (ht : onStrip b t) (θ : ℝ) :
    Dt ((array h Ω L b).U i) (t,θ) =
      toSpace (dt ((Planar.coefficients (geom h Ω b t) L).U i) (t,θ)) :=
  array_deriv h hΩ L i ht θ (1,0)

theorem Dx_array (h : fixedData c χ root) (hΩ : 0 < Ω)
    (L i : ℕ) (ht : onStrip b t) (θ : ℝ) :
    Dx ((array h Ω L b).U i) (t,θ) =
      toSpace (dx ((Planar.coefficients (geom h Ω b t) L).U i) (t,θ)) :=
  array_deriv h hΩ L i ht θ (0,1)

theorem y_array (h : fixedData c χ root) (hΩ : 0 < Ω)
    (L : ℕ) (ht : onStrip b t) (hi : 1 ≤ i) (θ : ℝ) :
    Ycoef c (array h Ω L b) i (t,θ) =
      toSpace (y (Planar.coefficients (geom h Ω b t) L) i (t,θ)) := by
  rw [Ycoef,if_neg (by omega : i ≠ 0),Dt_array h hΩ L i ht,y,map_add]
  rfl

theorem x_array (h : fixedData c χ root) (hΩ : 0 < Ω)
    (L : ℕ) (ht : onStrip b t) (hi : 1 ≤ i) (θ : ℝ) :
    Xcoef c (V c χ root Ω b) (array h Ω L b) i (t,θ) =
      toSpace (x (Planar.coefficients (geom h Ω b t) L) i (t,θ)) := by
  rw [Xcoef,if_neg (by omega : i ≠ 0),Dx_array h hΩ L (i+1) ht]
  rfl

theorem x_initial (h : fixedData c χ root) (hΩ : 0 < Ω)
    (L : ℕ) (ht : onStrip b t) (θ : ℝ) :
    Xcoef c (V c χ root Ω b) (array h Ω L b) 0 (t,θ) =
      toSpace (Planar.fullX (geom h Ω b t) t θ) := by
  rw [Xcoef,if_pos rfl,← velocity_agrees h hΩ ht,Planar.fullX,splitD_eq (good h hΩ b t),
    map_add,map_smul]
  have he : toSpace HyperbolicPlane.Profiles.e₁ = e₁ := by
    ext i
    change HyperbolicPlane.Profiles.e₁ i = _
    fin_cases i <;> simp [e₁,HyperbolicPlane.Profiles.e₁,EuclideanSpace.single_apply]
  rw [he]
  rfl

theorem Y_seed (h : fixedData c χ root) (Ω : ℝ) (b : ℕ) (t : ℝ) :
    Y c t = toSpace (Planar.seedY (geom h Ω b t).seed c t) := Y_agrees c t

theorem array_sums (h : fixedData c χ root) (hΩ : 0 < Ω) (L i : ℕ)
    (ht : onStrip b t) (θ : ℝ) :
    let a := Planar.coefficients (geom h Ω b t) L
    let A := Ycoef c (array h Ω L b)
    let B := Xcoef c (V c χ root Ω b) (array h Ω L b)
    convolution A A i (t,θ) = ttSum a i (t,θ) ∧
    convolution A B i (t,θ) = txSum a i (t,θ) ∧
    convolution B B i (t,θ) = xxSum a i (t,θ) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  all_goals
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨hj,hji⟩ := Finset.mem_Ico.mp hj
    have hi : 1 ≤ i-j := by omega
    first
    | rw [y_array h hΩ L ht hj,y_array h hΩ L ht hi,as_dot]
    | rw [y_array h hΩ L ht hj,x_array h hΩ L ht hi,as_dot]
    | rw [x_array h hΩ L ht hj,x_array h hΩ L ht hi,as_dot]

end IndependentInverse.Recursion
