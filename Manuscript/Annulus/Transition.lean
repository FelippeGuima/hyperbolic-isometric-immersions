import Manuscript.Annulus.StraightEnds

/-! Insert a single change of winding in any prescribed physical interval,
with explicit translating collars for both endpoints. -/
noncomputable section
open Set Filter
open scoped ContDiff Topology Real
open HyperbolicSpace.Annulus HyperbolicSpace.Blocks HyperbolicSpace.Blocks.Extension
namespace Manuscript.Annular

open private splice splice_fits splice_period splice_left splice_right
  eventually_radial tendsto_scale from HyperbolicSpace.Extend

variable {U B T d ε b c : ℝ} {G : Surface}

/-- Pick two disjoint cutting levels inside the supplied radial collars.
In particular, smoothness on the *closed* parameter interval suffices. -/
theorem transition_of_warpedJoin (hd : 0 < d) (he : ε = d * Real.exp T)
    (hb : b < T) (hc : T + ε*U < c)
    (hρ : ∀ u ∈ Icc 0 U, 0 < radialWeight B ε u)
    (hG : warpedJoin U (radialWeight B ε) (angularWeight ε) G)
    (h0 : ∀ t ≤ c, 0 < 1 - coeff B d 0 * Real.exp (2*t))
    (h1 : ∀ t ≤ c, 0 < 1 - coeff B d 1 * Real.exp (2*t)) :
    Transition B d b c := by
  obtain ⟨hp,hm,r,hr,hrU,y,z,Y,Z,hL,hR⟩ := hG
  have hε : 0 < ε := he.symm ▸ mul_pos hd (Real.exp_pos T)
  let u := r/3
  let v := U-r/3
  have hu : u ∈ Ioo 0 U := by unfold u; constructor <;> linarith
  have hv : v ∈ Ioo 0 U := by unfold v; constructor <;> linarith
  have huv : u < v := by unfold u v; linarith
  obtain ⟨x₀,h₀⟩ := straight_match (k := 0) (b := y) (Z := Y) (G := G) hε he hρ hu
    (by
      filter_upwards [Ioo_mem_nhds hu.1 hu.2,gt_mem_nhds (show u < r by unfold u; linarith)]
        with t ht ht'
      exact hL t (Ioo_subset_Icc_self ht) ht')
  obtain ⟨x₁,h₁⟩ := straight_match (k := 1) (b := z) (Z := Z) (G := G) hε he hρ hv
    (by
      filter_upwards [Ioo_mem_nhds hv.1 hv.2,lt_mem_nhds (show U-r < v by unfold v; linarith)]
        with t ht ht'
      exact hR t (Ioo_subset_Icc_self ht) ht')
  let a₀ := T + ε*u
  let a₁ := T + ε*v
  have hba : b < a₀ := hb.trans (lt_add_of_pos_right _ (mul_pos hε hu.1))
  have haa : a₀ < a₁ := add_lt_add_left (mul_lt_mul_of_pos_left huv hε) _
  have hac : a₁ < c := lt_trans (add_lt_add_left (mul_lt_mul_of_pos_left hv.2 hε) _) hc
  let L := straight B d 0 (ε*y) x₀
  let R := straight B d 1 (ε*z) x₁
  let J := rescale T ε d (representative U G)
  let K := splice a₀ L J
  let F := splice a₁ K R
  have hJ (p : Plane) (ht : p.1 ∈ Icc a₀ a₁) : Fits B d J p := by
    apply interior_fits hd hε he hm hρ
    have hlo : T + ε*u ≤ p.1 := ht.1
    have hhi : p.1 ≤ T + ε*v := ht.2
    change (p.1-T)/ε ∈ Ioo 0 U
    refine ⟨lt_of_lt_of_le hu.1 ?_,lt_of_le_of_lt ?_ hv.2⟩
    · rw [le_div_iff₀ hε]; linarith only [hlo]
    · rw [div_le_iff₀ hε]; linarith only [hhi]
  have hK : ∀ p : Plane, p.1 ∈ Icc b a₁ → Fits B d K p :=
    splice_fits h₀.symm (fun p ht => straight_fits hd _ _ p (h0 _ (ht.2.trans (haa.trans hac).le))) hJ
  have hmid : Match a₁ K J := splice_right haa
  have hF : ∀ p : Plane, p.1 ∈ Icc b c → Fits B d F p :=
    splice_fits (hmid.trans h₁) hK (fun p ht => straight_fits hd _ _ p (h1 _ ht.2))
  have hFb : Match b F L := (splice_left (hba.trans haa)).trans (splice_left hba)
  have hFc : Match c F R := splice_right hac
  refine ⟨F,![0,0,ε*y,x₀],![0,0,ε*z,x₁],fun p ht => (hF p ht).1,
    fun p ht => (hF p ht).2,?_,?_,?_⟩
  · exact splice_period _ (splice_period _ (revolution_period hd _ _ _)
      (rescaled_period hd T ε hp)) (revolution_period hd _ _ _)
  · intro p ht
    exact (hFb.germ ht).mono fun q hq => hq.trans (straight_identity _ _ _ _ _ q)
  · intro p ht
    exact (hFc.germ ht).mono fun q hq => hq.trans (straight_identity _ _ _ _ _ q)

/-- All interval endpoints and the radial contribution B are fixed
before the small radius is chosen. -/
theorem canTransition_of_warped (H : Proposition103) : CanTransition := by
  intro B hB b c hbc
  obtain ⟨U,hU,hcore⟩ := exponential_warp H B
  let T := (b+c)/2
  have hT : b < T := by unfold T; linarith
  have ht : T < c := by unfold T; linarith
  have hscale := tendsto_scale T
  have hwidth : ∀ᶠ ε in 𝓝[>] (0:ℝ), T + ε*U < c := by
    have hcont : Continuous (fun ε : ℝ => T + ε*U) := by fun_prop
    exact ((hcont.continuousAt (x := 0)).eventually
      (gt_mem_nhds (by simpa using ht : T + 0*U < c))).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
  have hnear := exponential_near B hU 1 (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [hpos,hscale.eventually hcore,hscale.eventually hwidth,
    eventually_radial B c hB 0,eventually_radial B c hB 1,hscale.eventually hnear]
    with d hd hG hw h0 h1 hn
  obtain ⟨G,hG⟩ := hG
  exact transition_of_warpedJoin hd rfl hT hw (fun _ hu => hn.1.pos le_rfl hu) hG h0 h1

end Manuscript.Annular
