import Manuscript.Planar.Scale
import Manuscript.Planar.LeadingCurl

/-! Passage from the limiting angular curl to all sufficiently high frequencies in §5. -/

noncomputable section
open Filter Real
open scoped ContDiff Matrix Topology

namespace HyperbolicPlane.Profiles.Planar
open private ordered_canonical from HyperbolicPlane.ProfileGrowth
open private curl_germ iter_germ smooth_curl det_continuous from HyperbolicPlane.FiniteCurlTransfer
open private tangent_smooth from HyperbolicPlane.FrameConvergence
open private planarModelDatum_smooth from Manuscript.Planar.LeadingCurl

/-- The second column of the observation frame carries the additional factor
a = cosh(cell midpoint). Hence the acceleration coefficient has scale a²/k. -/
private theorem relation_actual (F : Surface) {N : ℕ} (hN : 1 ≤ N) (c : Cell)
    {δ : ℝ} (hδ : 0 < δ) (p : Plane)
    (hd : δ < |(observationFrame (actualDatum F N c p)).det|) :
    let a := cosh (cellMidpoint c)
    let v := observedCramer δ (actualDatum F N c p)
    relation (fastMap F N c) p = ![a/frequency N c * v 0, v 2,
      a^2/frequency N c * v 1, v 3/2] := by
  let a := cosh (cellMidpoint c)
  let v := observedCramer δ (actualDatum F N c p)
  let A := observationFrame (actualDatum F N c p)
  let B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.transpose (normalizedFrame F N c p)
  have hA : A.det ≠ 0 := abs_pos.mp (hδ.trans hd)
  have hn : Matrix.det (normalizedFrame F N c p) ≠ 0 := by
    intro hz
    apply hA
    unfold A
    rw [actual_det, hz, mul_zero]
  have hB : IsUnit B.det := isUnit_iff_ne_zero.mpr (by simpa [B] using hn)
  have hv : A *ᵥ v = -(actualDatum F N c p).2 := by
    unfold v
    rw [observedCramer_eq hδ _ hd.le]
    change A *ᵥ (A⁻¹ *ᵥ _) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA), Matrix.one_mulVec]
  have he : normalizedRelation F N c p = ![v 0,a * v 1,v 2,v 3] := by
    apply Matrix.mulVec_injective_of_isUnit (B.isUnit_iff_isUnit_det.mpr hB)
    change B *ᵥ (B⁻¹ *ᵥ -(actualDatum F N c p).2) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hB, Matrix.one_mulVec, ← hv]
    ext i
    simp [A, B, a, observationFrame, actualDatum, normalizedFrame, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four]
    ring
  rw [relation_eq_normalized F hN c p hn]
  simp only [he, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three]
  have hc : cosh (cellMidpoint c) / frequency N c * (a * v 1) =
      cosh (cellMidpoint c)^2 / frequency N c * v 1 := by unfold a; ring
  rw [hc]
  rfl

private theorem actualDatum_smooth (F : Surface) (hf : ContDiff ℝ ∞ F) (N : ℕ) (c : Cell) :
    ContDiff ℝ ∞ (actualDatum F N c) := by
  obtain ⟨hT,hU⟩ := tangent_smooth hf N c
  have pd {f : Plane → V 4} (i : Fin 2) (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (partialD i f) :=
    (h.fderiv_right (by simp)).clm_apply contDiff_const
  exact ((hT.prodMk (contDiff_const.smul (pd 0 hT))).prodMk (hU.prodMk (pd 0 hU))).prodMk (pd 1 hU)

/-- The local determinant margin identifies every angular derivative of the
actual cleared curl with that of the smooth protected Cramer expression. -/
theorem fast_curl_jet_eq (F : Surface) (hf : ContDiff ℝ ∞ F) {N : ℕ} (hN : 1 ≤ N)
    (c : Cell) {δ : ℝ} (hδ : 0 < δ) (p : Plane)
    (hd : δ < |(observationFrame (actualDatum F N c p)).det|) (j : ℕ) :
    mixedD 0 j (clearedCurl (fastMap F N c)) p =
      mixedD 0 j (scaledCurl (cosh (cellMidpoint c)/frequency N c)
        (cosh (cellMidpoint c)^2/frequency N c) (observedCramer δ ∘ actualDatum F N c)) p := by
  let v := observedCramer δ ∘ actualDatum F N c
  let a := cosh (cellMidpoint c)
  have hn := (det_continuous (actualDatum_smooth F hf N c)).abs.continuousAt.eventually
    (lt_mem_nhds hd)
  have hc : relation (fastMap F N c) =ᶠ[𝓝 p] fun q =>
      ![a/frequency N c * v q 0,v q 2,a^2/frequency N c * v q 1,v q 3/2] :=
    hn.mono fun q hq => relation_actual F hN c hδ q hq
  rw [clearedCurl_eq_polynomial]
  exact (iter_germ (curl_germ (hc.mono fun _ h => congrFun h 0) (hc.mono fun _ h => congrFun h 1)
    (hc.mono fun _ h => congrFun h 2) (hc.mono fun _ h => congrFun h 3)) j).self_of_nhds

/-- The zero-scale polynomial is smooth globally after protecting the Cramer
solve. The comparison with the unprotected expression only uses a neighborhood of p. -/
theorem leading_curl_jet_eq (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (c : Cell) {δ : ℝ} (hδ : 0 < δ) (p : Plane)
    (ht : (radius (inCell g c) p.1 / cosh p.1) * dt (phase (inCell g c)) p > 3)
    (hd : δ < |(observationFrame (limitData g c p)).det|) (j : ℕ) :
    mixedD 0 j (scaledCurl 0 0 (observedCramer δ ∘ limitData g c)) p =
      iteratedDeriv j (limitingCurl (inCell g c) p.1) p.2 := by
  let G := inCell g c
  let a := cosh (cellMidpoint c)
  let v := observedCramer δ ∘ limitData g c
  let T := scaledCurl 0 0 v
  have hG : Admissible G.seed G.speed G.c G.E := hg
  have hD : ContDiff ℝ ∞ (limitData g c) := planarModelDatum_smooth hG a
  have hv : ContDiff ℝ ∞ v := (observedCramer_smooth δ).comp hD
  have hzero (i : Fin 4) : (fun q => (0:ℝ) * v q i) = 0 := by funext q; simp
  have hT : T = curlPolynomial 0 (fun q => v q 2) 0 (fun q => v q 3/2) := by
    dsimp only [T, scaledCurl]
    rw [hzero,hzero]
  have hTs : ContDiff ℝ ∞ T := by
    rw [hT]
    exact smooth_curl contDiff_const (contDiff_pi.mp hv 2) contDiff_const
      ((contDiff_pi.mp hv 3).div_const 2)
  have hnear := (det_continuous hD).abs.continuousAt.eventually (lt_mem_nhds hd)
  have he : v =ᶠ[𝓝 p] modelSolution G a :=
    hnear.mono fun _ hq => observedCramer_eq hδ _ hq.le
  have he₂ : (fun q => v q 2) =ᶠ[𝓝 p] fun q => modelSolution G a q 2 :=
    he.mono fun _ h => congrFun h 2
  have he₃ : (fun q => v q 3/2) =ᶠ[𝓝 p] fun q => modelSolution G a q 3/2 :=
    he.mono fun _ h => congrArg (fun u : V 4 => u 3/2) h
  have heq : T =ᶠ[𝓝 p] fun q => limitingCurl G q.1 q.2 := by
    rw [hT]
    exact (curl_germ .rfl he₂ .rfl he₃).trans
      (modelSolution_curl_germ hG (cosh_pos _) p ht (abs_pos.mp (hδ.trans hd)))
  have hs : (fun z => T (p.1,z)) =ᶠ[𝓝 p.2] limitingCurl G p.1 :=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually heq
  change (angularPartial^[j] T) (p.1,p.2) = _
  rw [← congrFun (angularIter_eq_slice T p.1 (fun _ => hTs.contDiffAt) j) p.2]
  exact hs.iteratedDeriv_eq j

/-- Lemma (iv-type). The twist and two determinant margins concern the same family,
and the order J of the transferred lower bound is independent of L. -/
theorem constructed_finiteType (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (htwist : ∀ c (p : Plane), belongs c p.1 →
      (radius (inCell g c) p.1 / cosh p.1) * dt (phase (inCell g c)) p > 3)
    (htype : ∃ J : ℕ, ∃ η > (0:ℝ), ∀ c (p : Plane), belongs c p.1 →
      η ≤ ∑ j ∈ Finset.range (J+1), iteratedDeriv j (limitingCurl (inCell g c) p.1) p.2 ^ 2)
    {δ : ℝ} (hδ : 0 < δ)
    (hlead : ∀ c (p : Plane), belongs c p.1 → δ < |(observationFrame (limitData g c p)).det|)
    (hfast : ∀ L ≥ 4, ∀ᶠ n : ℕ in atTop, ∀ c (p : Plane), belongs c p.1 →
      δ < |(observationFrame (actualDatum ((constructed g.seed g.speed g.c g.E).F L n) n c p)).det|) :
    FiniteTypeConclusion (constructed g.seed g.speed g.c g.E).F := by
  let F := (constructed g.seed g.speed g.c g.E).F
  obtain ⟨J,η,hη,H⟩ := htype
  obtain ⟨τ,hτ,hstable⟩ := finite_type_perturbation J hη
  refine ⟨J,η/4,by positivity,fun L hL => ?_⟩
  let A := fun n c => scaledCurl (cosh (cellMidpoint c)/frequency n c)
    (cosh (cellMidpoint c)^2/frequency n c) (observedCramer δ ∘ actualDatum (F L n) n c)
  let B := fun c => scaledCurl 0 0 (observedCramer δ ∘ limitData g c)
  have hc : ProfileJetLimit A B := curl_limit δ g hg L (by omega)
  have hj (j : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ c (p : Plane), belongs c p.1 →
      dist (mixedD 0 j (A n c) p) (mixedD 0 j (B c) p) < τ := by
    have hh := hc.close (List.replicate j 1 ++ List.replicate 0 0) τ hτ
    simpa only [ordered_canonical] using hh
  have hall := (eventually_all_finset (Finset.range (J+1))).mpr (fun j _ => hj j)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and ((hfast L hL).and hall))
  refine ⟨N,(hN N le_rfl).1,fun n hn c p hp => ?_⟩
  obtain ⟨hn₁,hd,hclose⟩ := hN n hn
  apply hstable _ _ (H c p hp)
  intro j hj'
  have h := hclose j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj')) c p hp
  rw [dist_comm,Real.dist_eq] at h
  rw [← leading_curl_jet_eq g hg c hδ p (htwist c p hp) (hlead c p hp) j,
    fast_curl_jet_eq (F L n) (constructed_expansion _ _ _ _ hg L n).smooth hn₁ c hδ p (hd c p hp) j]
  exact h

end HyperbolicPlane.Profiles.Planar
