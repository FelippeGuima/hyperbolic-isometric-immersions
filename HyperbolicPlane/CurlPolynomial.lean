import HyperbolicSpace.Definitions
import HyperbolicPlane.LeadingCurlSlices

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! The cleared curl as a differential polynomial of the four frame coefficients.
Its limiting expression (5.10) is valid at every angular zero. -/
noncomputable section
open scoped ContDiff Topology
namespace HyperbolicPlane.Profiles
open DifferentialInverse
open private partial_mul partial_sub partial_add partial_neg from HyperbolicPlane.DifferentialInverse

theorem clearedCurl_eq_polynomial (F : Surface) :
    clearedCurl F = curlPolynomial (fun p => relation F p 0) (fun p => relation F p 1)
      (fun p => relation F p 2) (fun p => relation F p 3) := by
  have hd : detQ F = curlDet (fun p => relation F p 2) (fun p => relation F p 3) := by
    funext p; simp [detQ,curlDet,pow_two]
  funext p
  unfold clearedCurl
  rw [hd]
  rfl

private theorem angle_deriv_slice {f : ScalarField} {p : Plane} (hf : SmoothAt f p) :
    deriv (fun z => f (p.1,z)) p.2 = dx f p :=
  ((hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv

private theorem angle_second_slice {f : ScalarField} {p : Plane} (hf : SmoothAt f p) :
    deriv (deriv (fun z => f (p.1,z))) p.2 = dx (dx f) p := by
  have he : deriv (fun z => f (p.1,z)) =ᶠ[nhds p.2] fun z => dx f (p.1,z) := by
    have hn : ContDiffAt ℝ 1 f p := hf.of_le (by simp)
    have hm := hn.eventually (by simp)
    have ht : Filter.Tendsto (fun z : ℝ => (p.1,z)) (nhds p.2) (nhds p) := (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [ht.eventually hm] with z h
    exact (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z
        ((hasDerivAt_const z p.1).prodMk (hasDerivAt_id z)) |>.deriv
  exact he.deriv_eq.trans (angle_deriv_slice (smooth_partial hf 1))

/-- Inserting the limiting coefficient fields in the undivided curl gives the
polynomial (5.10). Angular constancy of κ and λ at the point suffices. -/
theorem limiting_curl_polynomial (b u k l : ScalarField) (p : Plane)
    (hb : SmoothAt b p) (hu : SmoothAt u p) (hk : SmoothAt k p) (hl : SmoothAt l p)
    (hdk : dx k p = 0) (hdl : dx l p = 0) :
    curlPolynomial 0 (-(k*u)-(l+l)*b) 0 b p =
      leadingAngularCurl (fun z => b (p.1,z)) (fun z => u (p.1,z)) (k p) p.2 := by
  let w : ScalarField := -(k*u)-(l+l)*b-dt b
  have hx := smooth_partial hb 1
  have ht := smooth_partial hb 0
  have hw : SmoothAt w p := ((((hk.mul hu).neg).sub ((hl.add hl).mul hb)).sub ht)
  have hzero (i : Fin 2) : partialD i (0:ScalarField) = 0 := by funext z; simp [partialD]
  have hd : curlDet 0 b = -(b*b) := by simp [curlDet]
  have hh : curlH 0 (-(k*u)-(l+l)*b) 0 b = (-dx b-b*w,b*dx b) := by
    simp [curlH,w,hzero,dt,dx]
  have hθw : dx w p = -(k p*dx u p) - (l p + l p)*dx b p - dx (dt b) p := by
    change partialD 1 (-(k*u)-(l+l)*b-dt b) p = _
    rw [partial_sub 1 (f := -(k*u)-(l+l)*b) (g := dt b) (((hk.mul hu).neg).sub ((hl.add hl).mul hb)) ht,
      partial_sub 1 (f := -(k*u)) (g := (l+l)*b) (hk.mul hu).neg ((hl.add hl).mul hb),
      partial_neg 1 (k*u) p,partial_mul 1 (f := k) (g := u) hk hu,
      partial_mul 1 (f := l+l) (g := b) (hl.add hl) hb,partial_add 1 (f := l) hl hl]
    simp only [Pi.add_apply,show partialD 1 k p = 0 from hdk,show partialD 1 l p = 0 from hdl,dx]
    ring
  unfold curlPolynomial
  rw [hd,hh]
  simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply,Prod.fst,Prod.snd]
  rw [show dt (b*dx b) p = _ from partial_mul 0 hb hx,
      show dx (-dx b-b*w) p = _ from partial_sub 1 hx.neg (hb.mul hw),
      partial_neg 1 (dx b) p,partial_mul 1 (f := b) (g := w) hb hw,
      show dt (-(b*b)) p = _ from partial_neg 0 _ _,show dx (-(b*b)) p = _ from partial_neg 1 _ _,
      show partialD 0 (b*b) p = _ from partial_mul 0 hb hb,show partialD 1 (b*b) p = _ from partial_mul 1 hb hb]
  simp only [leadingAngularCurl,angle_deriv_slice hb,angle_deriv_slice hu,angle_second_slice hb,dt,dx] at hθw ⊢
  rw [hθw,partial_commute hb 0 1]
  simp only [w,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply,Pi.add_apply]
  ring

end HyperbolicPlane.Profiles
