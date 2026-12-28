import HyperbolicPlane.FiniteCurlTransfer

/-! Transfer of the common leading finite type to the actual fast maps in Lemma 5.2,
with the twist and translation witnesses used in Proposition 5.1. -/
noncomputable section
open Filter Real
open scoped ContDiff Topology
namespace HyperbolicPlane.Profiles
open private ordered_canonical from HyperbolicPlane.ProfileGrowth

theorem constructed_finiteType (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (H : FastDeterminantBounds (constructed g.seed g.speed g.c g.E).F) :
    FiniteTypeConclusion (constructed g.seed g.speed g.c g.E).F := by
  let F := (constructed g.seed g.speed g.c g.E).F
  obtain ⟨m,hm,Hm⟩ := leadingFrame_margin_of_fast g hg H
  let δ := m/4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨K,hK,HK⟩ := connectionK_bound g hg
  obtain ⟨J,η,hη,τ,hτ,C⟩ := uniform_leading_order g hg H K
  refine ⟨J,η,hη,fun L hL => ?_⟩
  have hL₁ : 1 ≤ L := by omega
  obtain ⟨n₁,hn₁,H₁⟩ := normalizedFrame_det_close g hg L hL₁ hδ
  let A := fun N c => normalizedCurl (cosh (cellMidpoint c)/frequency N c) (protectedFast δ (F L N) N c)
  let B := fun c => normalizedCurl 0 (protectedLeading δ g c)
  have hc : ProfileJetLimit A B := protectedCurl_limit δ g hg L hL₁
  have hj (j : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ c (p : Plane), belongs c p.1 →
      dist (mixedD 0 j (A n c) p) (mixedD 0 j (B c) p) < τ := by
    have hh := hc.close (List.replicate j 1 ++ List.replicate 0 0) τ hτ
    simpa only [ordered_canonical] using hh
  obtain ⟨n₂,H₂⟩ := eventually_atTop.mp ((eventually_all_finset (Finset.range (J+1))).mpr (fun j _ => hj j))
  refine ⟨max n₁ n₂,hn₁.trans (le_max_left ..),fun n hn c p hp => ?_⟩
  have hn' := (le_max_left n₁ n₂).trans hn
  have hsN := hn₁.trans hn'
  have hd : δ < |Matrix.det (normalizedFrame (F L n) n c p)| := by
    have h₁ := H₁ n hn' c p hp
    have h₂ := Hm c p hp
    have hr := abs_sub_abs_le_abs_sub (leadingFrame g c p.1 p.2).det (Matrix.det (normalizedFrame (F L n) n c p))
    rw [abs_sub_comm (leadingFrame g c p.1 p.2).det] at hr
    dsimp only [δ] at *
    linarith
  let t := p.1
  let θ := p.2
  let κ := connectionK g c t
  let v := fun j => mixedD 0 j (clearedCurl (fastMap (F L n) n c)) p
  apply C c t hp κ (HK c t hp) θ v
  intro j hj'
  have hm' (z : ℝ) : δ < |(leadingFrame g c t z).det| := (by dsimp [δ]; linarith : δ < m).trans_le (Hm c (t,z) hp)
  have h := H₂ n ((le_max_right ..).trans hn) j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj')) c p hp
  rw [dist_comm,Real.dist_eq] at h
  change |iteratedDeriv j (leadingAngularCurl (leadingB g c t) (leadingU g c t) (connectionK g c t)) θ -
    mixedD 0 j (clearedCurl (fastMap (F L n) n c)) p| < τ
  rw [← leading_curl_jet_eq g hg c hδ t θ hm' j,fast_curl_jet_eq (F L n)
    (constructed_expansion _ _ _ _ hg L n).smooth hsN c hδ p hd j]
  exact h

end HyperbolicPlane.Profiles
