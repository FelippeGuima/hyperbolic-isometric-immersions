import Manuscript.Annulus.StripMetric

/-! Section 11. Extend each straight collar using its constant third
coordinate and the primitive of the remaining radial speed. -/
noncomputable section
open Set Filter
open scoped ContDiff Topology Real
open HyperbolicSpace.Annulus HyperbolicSpace.Blocks HyperbolicSpace.Blocks.Extension
namespace Manuscript.Annular

open private profile_deriv rescale_circular speed_eq from HyperbolicSpace.Rescale
open private radial_continuous radial_smooth local_difference axial_deriv primitive
  primitive_smooth from HyperbolicSpace.Turn
variable {U B T d ε u : ℝ} {G : Surface} {k : ℕ}

def scaledHeight (T ε : ℝ) (Z : ℝ → ℝ) (t : ℝ) := ε * Z (back T ε t)

theorem collar_speed (hρ : 0 < radialWeight B ε u) (hu : u ∈ Ioo 0 U) (k : ℕ) :
    Real.sqrt ((radialWeight B ε u)^2 -
      (derivWithin (angularWeight ε) (Icc 0 U) u / 3^k)^2) = speed B ε k u := by
  have hd : HasDerivAt (angularWeight ε) (ε * angularWeight ε u) u := by
    simpa only [angularWeight, mul_one, mul_comm] using
      ((hasDerivAt_id' u).const_mul ε).exp
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 hu.2),hd.deriv,
    radialWeight_sq hρ,div_pow,mul_pow,angularWeight_sq,speed]
  congr 1
  rw [div_pow,one_pow]
  ring

/-- The scaled prescribed height has the same derivative as the axial
primitive at each interior point of either collar. -/
theorem scaled_collar {b : ℝ} {Z : ℝ → ℝ} {t : ℝ}
    (hε : 0 < ε) (he : ε = d * Real.exp T)
    (ht : back T ε t ∈ Ioo 0 U) (hρ : 0 < radialWeight B ε (back T ε t))
    (hc : warpedEnd U (radialWeight B ε) (angularWeight ε) G k b Z (back T ε t)) :
    HasDerivAt (scaledHeight T ε Z) (HyperbolicSpace.Blocks.Extension.radial (coeff B d k) t) t ∧
    ∀ x, rescale T ε d (representative U G) (t,x) =
      revolution d k (fun _ => ε*b) (scaledHeight T ε Z) (t,x) := by
  have hd := hc.1.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  rw [collar_speed hρ ht,speed_eq T t B k hε he] at hd
  refine ⟨profile_deriv T hε hd,fun x => ?_⟩
  have hm : G (coords T ε d (t,x)) = circular ε k (fun _ => b) Z (coords T ε d (t,x)) :=
    hc.2 (x/d)
  have hr : representative U G (coords T ε d (t,x)) = G (coords T ε d (t,x)) :=
    if_pos (Ioo_subset_Icc_self ht)
  rw [rescale,hr,hm,rescale_circular T hε he]
  rfl

def straight (B d : ℝ) (k : ℕ) (b c : ℝ) : Surface :=
  revolution d k (fun _ => b) (fun t => axial (coeff B d k) t + c)

theorem straight_identity (B d : ℝ) (k : ℕ) (b c : ℝ) (p : Plane) :
    straight B d k b c p = endMap B d k p + ![0,0,b,c] := by
  funext i
  fin_cases i <;> simp [straight,revolution,endMap,coeff]

theorem straight_fits (hd : 0 < d) (b c : ℝ) (p : Plane)
    (hr : 0 < 1 - coeff B d k * Real.exp (2*p.1)) :
    Fits B d (straight B d k b c) p := by
  let R := coeff B d k
  have hs : ContDiffAt ℝ ∞ (axial R) p.1 := by
    have h := primitive_smooth (R := R) (radial_continuous R) (fun _ ht => radial_smooth ht)
      0 0 hr
    have hax : primitive (HyperbolicSpace.Blocks.Extension.radial R) 0 0 = axial R := by
      funext t
      rw [primitive,zero_add]
      rfl
    exact hax ▸ h
  refine fits_revolution hd contDiffAt_const (hs.add contDiffAt_const)
    (hasDerivAt_const _ b) ((axial_deriv R _).add_const c) ?_
  rw [zero_pow (by decide : 2 ≠ 0), zero_add]
  exact Real.sq_sqrt hr.le

/-- Place the cut strictly inside the collar. At the cut the two physical
descriptions agree on an open neighborhood for every angle. -/
theorem straight_match {b : ℝ} {Z : ℝ → ℝ}
    (hε : 0 < ε) (he : ε = d * Real.exp T)
    (hρ : ∀ v ∈ Icc 0 U, 0 < radialWeight B ε v)
    (hu : u ∈ Ioo 0 U)
    (hc : ∀ᶠ v in 𝓝 u, warpedEnd U (radialWeight B ε) (angularWeight ε) G k b Z v) :
    ∃ c : ℝ, Match (T + ε*u) (rescale T ε d (representative U G))
      (straight B d k (ε*b) c) := by
  let r := T + ε*u
  let R := coeff B d k
  let F := scaledHeight T ε Z
  have ht : Tendsto (back T ε) (𝓝 r) (𝓝 u) := by
    have hs : Continuous (back T ε) := by unfold back; fun_prop
    have hr : back T ε r = u := by
      rw [back,show r = T + ε*u from rfl,add_sub_cancel_left,mul_div_cancel_left₀ _ hε.ne']
    simpa only [ContinuousAt, hr] using (hs.continuousAt (x := r))
  have ho : ∀ᶠ v in 𝓝 u, v ∈ Ioo 0 U := Ioo_mem_nhds hu.1 hu.2
  have hg := (ht.eventually (ho.and hc)).mono
    (fun t hv => scaled_collar hε he hv.1 (hρ _ (Ioo_subset_Icc_self hv.1)) hv.2)
  have hdiff : ∀ᶠ t in 𝓝 r, F t - axial R t = F r - axial R r :=
    local_difference (hg.mono fun t hv => ⟨_,hv.1,axial_deriv R t⟩)
  refine ⟨F r - axial R r,?_⟩
  unfold Match
  filter_upwards [hg,hdiff] with t hv heq
  intro x
  rw [hv.2 x]
  have hv' : scaledHeight T ε Z t = axial R t + (F r - axial R r) := by
    change F t = _
    linarith
  simp only [straight,revolution,hv']
  rfl

end Manuscript.Annular
