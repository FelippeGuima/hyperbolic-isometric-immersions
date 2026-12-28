import HyperbolicSpace.Rescale

/-! Completing the change of winding using the two straightened collars. -/

noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace HyperbolicSpace.Blocks
open HyperbolicSpace.Annulus

namespace Extension

variable {B d b c r : ℝ} {L F G : Surface}

theorem Match.symm (he : Match r F G) : Match r G F :=
  he.mono fun _ ht x => (ht x).symm

theorem Match.trans {H : Surface} (he : Match r F G) (hf : Match r G H) :
    Match r F H :=
  (he.and hf).mono fun _ ht x => (ht.1 x).trans (ht.2 x)

theorem Match.germ (he : Match r F G) {p : Plane} (hp : p.1 = r) : F =ᶠ[𝓝 p] G := by
  subst r
  have hc : Tendsto Prod.fst (𝓝 p) (𝓝 p.1) := continuousAt_fst
  exact (hc.eventually he).mono fun q hq => hq q.2

theorem Fits.congr {p : Plane} (hf : Fits B d F p) (he : G =ᶠ[𝓝 p] F) : Fits B d G p := by
  refine ⟨hf.1.congr_of_eventuallyEq he, ?_⟩
  rw [he.fderiv_eq]
  exact hf.2

private def splice (r : ℝ) (L F : Surface) (p : Plane) : Vec :=
  if p.1 < r then L p else F p

private theorem splice_left (h : b < r) : Match b (splice r L F) L := by
  unfold Match
  filter_upwards [gt_mem_nhds h] with t ht
  intro x
  exact if_pos ht

private theorem splice_right (h : r < c) : Match c (splice r L F) F := by
  unfold Match
  filter_upwards [lt_mem_nhds h] with t ht
  intro x
  exact if_neg (not_lt.mpr (le_of_lt ht))

private theorem splice_period (r : ℝ) (hL : Period d L) (hF : Period d F) :
    Period d (splice r L F) := by
  intro t x
  by_cases ht : t < r
  · simp only [splice, if_pos ht]
    exact hL t x
  · simp only [splice, if_neg ht]
    exact hF t x

/-- On the common collar, either formula gives a smooth representative
on an open neighbourhood of each point of the seam. -/
private theorem splice_fits
    (he : Match r L F)
    (hL : ∀ p : Plane, p.1 ∈ Icc b r → Fits B d L p)
    (hF : ∀ p : Plane, p.1 ∈ Icc r c → Fits B d F p)
    (p : Plane) (hp : p.1 ∈ Icc b c) : Fits B d (splice r L F) p := by
  rcases lt_trichotomy p.1 r with h | h | h
  · exact (hL p ⟨hp.1,h.le⟩).congr ((splice_left h).germ rfl)
  · refine (hF p ⟨h.ge,hp.2⟩).congr ?_
    filter_upwards [he.germ h] with q hq
    simp only [splice, hq, ite_self]
  · exact (hF p ⟨h.le,hp.2⟩).congr ((splice_right h).germ rfl)

/-- For fixed B and the compact strip, the unused radial speed stays
strictly positive as d tends to zero. -/
private theorem eventually_radial (B c : ℝ) (hB : 0 ≤ B) (k : ℕ) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ t ≤ c,
      0 < 1 - coeff B d k * Real.exp (2*t) := by
  let f (d : ℝ) := coeff B d k * Real.exp (2*c)
  have hf : Continuous f := by unfold f coeff radius; fun_prop
  have hz : f 0 < 1 := by simp [f, coeff, radius]
  have hsmall : ∀ᶠ d in 𝓝[>] (0 : ℝ), f d < 1 :=
    ((hf.continuousAt (x := 0)).eventually (gt_mem_nhds hz)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hsmall] with d hd
  intro t ht
  have hR : 0 ≤ coeff B d k := by unfold coeff; positivity
  exact sub_pos.mpr (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (Real.exp_monotone (by linarith : 2*t ≤ 2*c)) hR) hd)

private theorem tendsto_scale (T : ℝ) :
    Tendsto (fun d : ℝ => d * Real.exp T) (𝓝[>] 0) (𝓝[>] 0) := by
  have hd : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d := self_mem_nhdsWithin
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,hd.mono fun _ h => mul_pos h (Real.exp_pos T)⟩
  have hc : Continuous (fun d : ℝ => d * Real.exp T) := by fun_prop
  simpa only [ContinuousAt, zero_mul] using
    (hc.continuousAt (x := 0)).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))

/-- Straighten at each end and paste on an open collar. Outside the strip
the same formula is used on every parallel, preserving periodicity there. -/
theorem transition_of_core {T ε δ U : ℝ} (hd : 0 < d) (he : ε = d * Real.exp T)
    (hb : b < T) (hU : 0 < U) (hc : T + ε*U < c) (hcore : Core B ε δ U)
    (h0 : ∀ t ≤ c, 0 < 1 - coeff B d 0 * Real.exp (2*t))
    (h1 : ∀ t ≤ c, 0 < 1 - coeff B d 1 * Real.exp (2*t)) : Transition B d b c := by
  let S := T + ε*U
  have hε : 0 < ε := he.symm ▸ mul_pos hd (Real.exp_pos T)
  have hTS : T < S := lt_add_of_pos_right _ (mul_pos hε hU)
  obtain ⟨J,hp,hfit,hleft,hright⟩ := rescaled_core T hd he hcore
  obtain ⟨L,v,hLp,hLf,hLT,hLb⟩ := turn hd hb.ne' hleft
  obtain ⟨R,w,hRp,hRf,hRS,hRc⟩ := turn hd hc.ne hright
  let K := splice T L J
  let F := splice S K R
  have hK : ∀ p : Plane, p.1 ∈ Icc b S → Fits B d K p :=
    splice_fits hLT.symm (fun p hp => hLf p (h0 _ (hp.2.trans (hTS.trans hc).le))) hfit
  have hKS : Match S K J := splice_right hTS
  have hF : ∀ p : Plane, p.1 ∈ Icc b c → Fits B d F p :=
    splice_fits (hKS.trans hRS) hK (fun p hp => hRf p (h1 _ hp.2))
  have hFb : Match b F (fun p => endMap B d 0 p + v) :=
    (splice_left (hb.trans hTS)).trans ((splice_left hb).trans hLb)
  have hFc : Match c F (fun p => endMap B d 1 p + w) := (splice_right hc).trans hRc
  exact ⟨F,v,w,fun p h => (hF p h).1, fun p h => (hF p h).2,
    splice_period S (splice_period T hLp hp) hRp, fun _ h => hFb.germ h,
    fun _ h => hFc.germ h⟩

end Extension

open Extension

/-- The §10 core can be placed inside any prescribed radial interval
once the initial radius is small enough. -/
theorem canTransition_of_core (h : CanCore) : CanTransition := by
  intro B hB b c hbc
  obtain ⟨δ,U,_,hU,hcore⟩ := h B hB
  let T := (b + c) / 2
  have hT : b < T := by unfold T; linarith
  have ht : T < c := by unfold T; linarith
  have hscale := tendsto_scale T
  have hwidth : ∀ᶠ ε in 𝓝[>] (0 : ℝ), T + ε*U < c := by
    have hc : Continuous (fun ε : ℝ => T + ε*U) := by fun_prop
    exact ((hc.continuousAt (x := 0)).eventually
      (gt_mem_nhds (by simpa using ht : T + 0*U < c))).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d := self_mem_nhdsWithin
  filter_upwards [hpos,hscale.eventually hcore,hscale.eventually hwidth,
    eventually_radial B c hB 0,eventually_radial B c hB 1] with d hd hG hw h0 h1
  exact transition_of_core hd rfl hT hU hw hG h0 h1

end HyperbolicSpace.Blocks
