import HyperbolicPlane.ConnectionRegularity
import HyperbolicPlane.CurlJetLimits

/-! Identification of the ordinary derivatives of the finite and limiting curls with
their smooth auxiliary representatives on the actual nonsingular angular charts. -/
noncomputable section
open Filter Real
open scoped ContDiff Matrix Topology
namespace HyperbolicPlane.Profiles
open private observation_leading true_leading from HyperbolicPlane.CurlJetLimits
open private conn_jet from HyperbolicPlane.ConnectionRegularity
open private tangent_smooth from HyperbolicPlane.FrameConvergence
open private pull_derivative from HyperbolicPlane.ShearCurvature

private theorem partial_germ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : Plane → X}
    {p : Plane} (h : f =ᶠ[𝓝 p] g) (i : Fin 2) : partialD i f =ᶠ[𝓝 p] partialD i g :=
  (h.fderiv (𝕜 := ℝ)).mono fun _ e => congrArg (fun A : Plane →L[ℝ] X => A (if i=0 then (1,0) else (0,1))) e

private theorem curl_germ {ct cy a b ct' cy' a' b' : ScalarField} {p : Plane}
    (ht : ct =ᶠ[𝓝 p] ct') (hy : cy =ᶠ[𝓝 p] cy') (ha : a =ᶠ[𝓝 p] a') (hb : b =ᶠ[𝓝 p] b') :
    curlPolynomial ct cy a b =ᶠ[𝓝 p] curlPolynomial ct' cy' a' b' := by
  have v := (ht.sub (partial_germ ha 0)).sub (partial_germ hb 1)
  have w := hy.sub (partial_germ hb 0)
  have d := ha.sub (hb.mul hb)
  have h₀ := v.sub (hb.mul w)
  have h₁ := (ha.mul w).sub (hb.mul v)
  exact ((d.mul ((partial_germ h₁ 0).sub (partial_germ h₀ 1))).sub ((partial_germ d 0).mul h₁)).add
    ((partial_germ d 1).mul h₀)

private theorem smooth_curl {ct cy a b : ScalarField} (ht : ContDiff ℝ ∞ ct) (hy : ContDiff ℝ ∞ cy)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (curlPolynomial ct cy a b) := by
  have pd (i : Fin 2) {f : ScalarField} (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (partialD i f) :=
    (h.fderiv_right (by simp)).clm_apply contDiff_const
  have v := (ht.sub (pd 0 ha)).sub (pd 1 hb)
  have w := hy.sub (pd 0 hb)
  have d := ha.sub (hb.mul hb)
  have h₀ := v.sub (hb.mul w)
  have h₁ := (ha.mul w).sub (hb.mul v)
  exact ((d.mul ((pd 0 h₁).sub (pd 1 h₀))).sub ((pd 0 d).mul h₁)).add ((pd 1 d).mul h₀)

private theorem datum_smooth {T U : Plane → V 4} (hT : ContDiff ℝ ∞ T) (hU : ContDiff ℝ ∞ U) :
    ContDiff ℝ ∞ (cramerDatum T U) := by
  have pd {f : Plane → V 4} (i : Fin 2) (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (partialD i f) :=
    (h.fderiv_right (by simp)).clm_apply contDiff_const
  exact ((hT.prodMk (pd 0 hT)).prodMk (hU.prodMk (pd 0 hU))).prodMk (pd 1 hU)

private theorem det_continuous {f : Plane → CramerInput} (hf : ContDiff ℝ ∞ f) :
    Continuous (fun p => (observationFrame (f p)).det) := by
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have h := hf.continuous
  fin_cases j <;> unfold observationFrame <;> simp [Matrix.transpose_apply] <;> fun_prop

private theorem iter_germ {f g : ScalarField} {p : Plane} (h : f =ᶠ[𝓝 p] g) (j : ℕ) :
    (dx^[j] f) =ᶠ[𝓝 p] (dx^[j] g) := by
  induction j with
  | zero => exact h
  | succ j ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply']; exact partial_germ ih 1

theorem fast_curl_jet_eq (F : Surface) (hf : ContDiff ℝ ∞ F) {N : ℕ} (hN : 1 ≤ N) (c : Cell)
    {δ : ℝ} (hδ : 0 < δ) (p : Plane) (hp : δ < |Matrix.det (normalizedFrame F N c p)|) (j : ℕ) :
    mixedD 0 j (clearedCurl (fastMap F N c)) p = mixedD 0 j
      (normalizedCurl (cosh (cellMidpoint c)/frequency N c) (protectedFast δ F N c)) p := by
  let v := protectedFast δ F N c
  let ε := cosh (cellMidpoint c)/frequency N c
  let G := fastMap F N c
  obtain ⟨hT,hU⟩ := tangent_smooth hf N c
  have hd := (det_continuous (datum_smooth hT hU)).abs
  have H (q : Plane) : (observationFrame (fastDatum F N c q)).det = Matrix.det (normalizedFrame F N c q) :=
    Matrix.det_transpose _
  have hn : ∀ᶠ q in 𝓝 p, δ < |(observationFrame (fastDatum F N c q)).det| :=
    hd.continuousAt.eventually (lt_mem_nhds (hp.trans_eq (congrArg abs (H p).symm)))
  have hc : (fun q => relation G q) =ᶠ[𝓝 p] (fun q => ![ε*v q 0,v q 2,ε*v q 1,v q 3/2]) := by
    filter_upwards [hn] with q hq
    have he : v q = normalizedRelation F N c q := observedCramer_eq hδ _ hq.le
    rw [he]
    have hm : 0 < |Matrix.det (normalizedFrame F N c q)| := (hδ.trans hq).trans_eq (congrArg abs (H q))
    exact relation_eq_normalized F hN c q (abs_pos.mp hm)
  rw [clearedCurl_eq_polynomial]
  exact (iter_germ (curl_germ (hc.mono fun _ h => congrFun h 0) (hc.mono fun _ h => congrFun h 1)
    (hc.mono fun _ h => congrFun h 2) (hc.mono fun _ h => congrFun h 3)) j).self_of_nhds

theorem leading_curl_jet_eq (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (c : Cell)
    {δ : ℝ} (hδ : 0 < δ) (t θ : ℝ) (H : ∀ z, δ < |(leadingFrame g c t z).det|) (j : ℕ) :
    mixedD 0 j (normalizedCurl 0 (protectedLeading δ g c)) (t,θ) =
      iteratedDeriv j (leadingAngularCurl (leadingB g c t) (leadingU g c t) (connectionK g c t)) θ := by
  let v := protectedLeading δ g c
  let T := normalizedCurl 0 v
  let k : ScalarField := fun p => connectionK g c p.1
  let l : ScalarField := fun p => connectionL g c p.1
  let u : ScalarField := fun p => v p 1
  let b : ScalarField := fun p => v p 3/2
  have hy := (seedY_smooth g.seed g.c).comp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : Plane → ℝ))
  have hd : ContDiff ℝ ∞ (limitDatum g c) := datum_smooth hy ((modelTangent_growth g hg).smooth c)
  have hv : ContDiff ℝ ∞ v := (observedCramer_smooth δ).comp hd
  have hu : ContDiff ℝ ∞ u := contDiff_pi.mp hv 1
  have hb : ContDiff ℝ ∞ b := (contDiff_pi.mp hv 3).div_const 2
  obtain ⟨hK,hL⟩ := conn_jet g hg c
  have hk : ContDiff ℝ ∞ k := hK.comp contDiff_fst
  have hl : ContDiff ℝ ∞ l := hL.comp contDiff_fst
  have hzero (i : Fin 4) : (fun p => (0:ℝ)*v p i) = 0 := by funext p; simp
  have hT : T = curlPolynomial 0 (fun p => v p 2) 0 b := by dsimp [T,normalizedCurl]; rw [hzero,hzero]
  have hTs : ContDiff ℝ ∞ T := by
    rw [hT]
    exact smooth_curl contDiff_const (contDiff_pi.mp hv 2) contDiff_const hb
  have d (p : Plane) : (observationFrame (limitDatum g c p)).det = (leadingFrame g c p.1 p.2).det := by
    rw [observation_leading g hg,Matrix.det_transpose]
  have ht (p : Plane) (h : δ ≤ |(observationFrame (limitDatum g c p)).det|) : v p = leadingRelation g c p.1 p.2 :=
    (observedCramer_eq hδ _ h).trans (true_leading g hg c p)
  have hreal (z : ℝ) : v (t,z) = leadingRelation g c t z := ht _ (by rw [d]; exact (H z).le)
  have hbf : (fun z => b (t,z)) = leadingB g c t := funext fun z => congrArg (fun y : V 4 => y 3/2) (hreal z)
  have huf : (fun z => u (t,z)) = leadingU g c t := funext fun z => congrFun (hreal z) 1
  have he (z : ℝ) : T (t,z) = leadingAngularCurl (leadingB g c t) (leadingU g c t) (connectionK g c t) z := by
    let p : Plane := (t,z)
    have hn : ∀ᶠ q in 𝓝 p, δ < |(observationFrame (limitDatum g c q)).det| :=
      (det_continuous hd).abs.continuousAt.eventually (lt_mem_nhds ((H z).trans_eq (congrArg abs (d p).symm)))
    have hc : (fun q => v q 2) =ᶠ[𝓝 p] (-(k*u)-(l+l)*b) := by
      filter_upwards [hn] with q hq
      have hm := (hδ.trans hq).trans_eq (congrArg abs (d q))
      have h := leading_tangential_relation g hg c q.1 q.2 (abs_pos.mp hm)
      change v q 2 = -(connectionK g c q.1 * v q 1) - (connectionL g c q.1 + connectionL g c q.1)*(v q 3/2)
      rw [ht q hq.le]
      dsimp only at h
      rw [h]
      ring
    have hdk : dx k p = 0 := by simpa using pull_derivative (hK.differentiable (by simp)) 1 p
    have hdl : dx l p = 0 := by simpa using pull_derivative (hL.differentiable (by simp)) 1 p
    rw [hT]
    change curlPolynomial 0 (fun q => v q 2) 0 b p = _
    rw [(curl_germ (Filter.EventuallyEq.rfl (f := (0:ScalarField))) hc Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl).self_of_nhds]
    exact (limiting_curl_polynomial b u k l p hb.contDiffAt hu.contDiffAt hk.contDiffAt hl.contDiffAt hdk hdl).trans
      (by dsimp [p]; rw [hbf,huf])
  change (angularPartial^[j] T) (t,θ) = _
  rw [← congrFun (angularIter_eq_slice T t (fun _ => hTs.contDiffAt) j) θ,funext he]

end HyperbolicPlane.Profiles
