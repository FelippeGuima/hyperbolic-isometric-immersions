import HyperbolicPlane.SliceRealization
import HyperbolicPlane.GeometricInverse

/-! The finite leading order and stability tolerance on all frequency cells of one
constructed family, for any bounded, angle-independent connection coefficient. -/
noncomputable section
open Real
open scoped ContDiff
namespace HyperbolicPlane.Profiles

open private axis_growth offset_growth bias_profile slice_normal slice_tangent smooth_time from HyperbolicPlane.SliceRealization
open private growth_time_deriv from HyperbolicPlane.TwistSpeed

private theorem time_pair_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Cell → ℝ → E} (h : ProfileGrowth 0 (fun c (p : Plane) => f c p.1)) :
    ∃ B > (0:ℝ), ∀ c t, belongs c t → ‖f c t‖ ≤ B ∧ ‖deriv (f c) t‖ ≤ B := by
  obtain ⟨A,hA,HA⟩ := h.jets []
  obtain ⟨_,C,hC,HC⟩ := growth_time_deriv h
  refine ⟨max A C,hA.trans_le (le_max_left ..),fun c t ht => ⟨?_,(HC c t ht).trans (le_max_right ..)⟩⟩
  exact (show ‖f c t‖ ≤ A by simpa [orderedJet] using HA c (t,0) ht).trans (le_max_left ..)

/-- The eight columns, bias, switch, and the first derivatives entering every
actual slice stay in a single ball on the full collection of closed cells. -/
theorem actualSlice_bound (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (K : ℝ) :
    ∃ B > (0:ℝ), ∀ cell t, belongs cell t → ∀ κ, |κ| ≤ K → ‖actualSlice g cell t κ‖ ≤ B := by
  obtain ⟨S,hS,HS⟩ := time_pair_bound (switching_growth g.seed)
  obtain ⟨E,hE,HE⟩ := time_pair_bound (f := fun _ => bias g) (bias_profile g hg)
  obtain ⟨Y,hY,HY⟩ := time_pair_bound (f := fun _ => seedY g.seed g.c) (seed_time_profile g.seed g.c 0)
  obtain ⟨D,hD,HD⟩ := time_pair_bound (offset_growth g hg)
  obtain ⟨A,hA,HA⟩ := time_pair_bound (axis_growth g hg 0)
  obtain ⟨F,hF,HF⟩ := time_pair_bound (axis_growth g hg 1)
  let B := S+E+Y+D+A+F+|K|
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B,hB,fun c t ht κ hk => ?_⟩
  have s := HS c t ht
  have e := HE c t ht
  have y := HY c t ht
  have d := HD c t ht
  have a := HA c t ht
  have f := HF c t ht
  have bounds (x : ℝ) (hx : x ≤ S ∨ x ≤ E ∨ x ≤ Y ∨ x ≤ D ∨ x ≤ A ∨ x ≤ F ∨ x ≤ K) : x ≤ B := by
    dsimp [B]
    rcases hx with h|h|h|h|h|h|h <;> linarith [abs_nonneg K,le_abs_self K]
  change max (max _ _) (max (max _ _) (max _ _)) ≤ B
  simp only [max_le_iff]
  refine ⟨⟨bounds _ (by tauto),bounds _ (by tauto)⟩,⟨bounds _ (by tauto),bounds _ (by tauto)⟩,
    bounds _ (by exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hk)))))),?_⟩
  apply (pi_norm_le_iff_of_nonneg hB.le).mpr
  intro i
  fin_cases i
  · exact bounds _ (Or.inr (Or.inr (Or.inl y.1)))
  · exact bounds _ (Or.inr (Or.inr (Or.inl y.2)))
  · exact bounds _ (Or.inr (Or.inr (Or.inr (Or.inl d.1))))
  · exact bounds _ (Or.inr (Or.inr (Or.inr (Or.inl d.2))))
  · exact bounds _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a.1)))))
  · exact bounds _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl f.1))))))
  · exact bounds _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a.2)))))
  · exact bounds _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl f.2))))))

theorem actualSlice_good (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (cell : Cell) (t κ δ : ℝ)
    (ht : belongs cell t) (hd : ∀ z, δ ≤ |(leadingFrame g cell t z).det|) :
    AngularSlice.good g.seed.amplitude δ (1/64) (actualSlice g cell t κ) := by
  intro θ
  dsimp only
  rw [actualSlice_frame g hg,slice_normal,slice_tangent]
  have H := angularPerp_model_pairings g hg cell (t,θ)
  have hr := normalized_radius_lower g hg cell t ht
  have hmul (a : ℝ) (x y : V 4) : dot (a • x) y = a * dot x y := smul_dotProduct ..
  have hmul' (a : ℝ) (x y : V 4) : dot x (a • y) = a * dot x y := dotProduct_smul ..
  change _ ∧ _ ∧ dot _ (seedY g.seed g.c t) = 0 ∧ dot _ (deriv (seedY g.seed g.c) t) = 0 ∧ _
  simp only [hmul,hmul',H.1,H.2.1,H.2.2.2,H.2.2.1,mul_one,mul_zero,and_true]
  exact ⟨hd θ,by nlinarith [sq_nonneg (radius g t/cosh (cellMidpoint cell)-1/8)]⟩

set_option maxHeartbeats 800000 in
/-- One stable finite order for the genuine leading Cramer coefficients at every
time and angle, with the same parameters as the two actual determinant margins. -/
theorem uniform_leading_order (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (hf : FastDeterminantBounds (constructed g.seed g.speed g.c g.E).F) (K : ℝ) :
    ∃ J : ℕ, ∃ η > (0:ℝ), ∃ τ > (0:ℝ), ∀ cell t, belongs cell t → ∀ κ, |κ| ≤ K → ∀ θ (v : ℕ → ℝ),
      (∀ j ≤ J, |iteratedDeriv j (leadingAngularCurl (leadingB g cell t) (leadingU g cell t) κ) θ - v j| < τ) →
        η ≤ ∑ j ∈ Finset.range (J+1), (v j)^2 := by
  obtain ⟨δ,hδ,Hδ⟩ := leadingFrame_margin_of_fast g hg hf
  obtain ⟨B,_,HB⟩ := actualSlice_bound g hg K
  obtain ⟨J,η,hη,τ,hτ,H⟩ := AngularSlice.uniform_slice_order g.seed.amplitude_gt B hδ (by norm_num : (0:ℝ)<1/64)
  refine ⟨J,η,hη,τ,hτ,fun c t ht κ hk θ v hv => ?_⟩
  have hq : (actualSlice g c t κ).admissible := (hg.2.2.2.2 t).2
  apply H (actualSlice g c t κ) (HB c t ht κ hk) hq (actualSlice_good g hg c t κ δ ht (fun z => Hδ c (t,z) ht)) θ v
  simp only [actualSlice_coeff g hg]
  exact hv

end HyperbolicPlane.Profiles
