import Review.StripPresentation
import Review.CompareTwoRemaining
import Review.CompareTwo
import Review.RecursionTargets
import Review.CompareHamilton
import Review.CompareEight
import Review.CompareEightSeeley
import Review.AgreementRelative
import Review.AgreementHamilton
import Review.AgreementSeeley
import Review.AgreementFlat
import Review.AgreementWarped
import Review.AgreementInverse
import Review.AgreementFinite
import Review.InverseChecks
import Review.AgreementCorrection
import Manuscript
import Review.CorrectionChecks
import Review.IndependentRelative
import Review.SeriesChecks
import Review.RibbonChecks
import Review.AgreementRibbon
import Manuscript.Lemma91
import Manuscript.GraphProof
import Review.AgreementC
import HyperbolicPlane.PlaneMotion
import HyperbolicPlane.ThinSeed
import HyperbolicPlane.Nonplanar
import HyperbolicSpace.PeriodSanity
import HyperbolicSpace.FrameSanity
import HyperbolicSpace.AnnulusSanity
import HyperbolicSpace.Angular
import HyperbolicSpace.Metric
import Review.Agreement
import HyperbolicPlane.Geometry

open scoped ContDiff
open HyperbolicSpace

example : HyperbolicPlane.MainStatement ↔ IndependentA.theoremA := agreementA
example : ImmersionStatement ↔ IndependentB.theoremB := agreementB

example (u v : HyperbolicPlane.Plane) :
    HyperbolicPlane.fermiMetric (0,0) u v = u.1*v.1 + u.2*v.2 := by
  simp [HyperbolicPlane.fermiMetric]

example (p : HyperbolicPlane.Plane) (v : HyperbolicPlane.Plane) (hv : v ≠ 0) :
    0 < HyperbolicPlane.fermiMetric p v v := HyperbolicPlane.fermiMetric_pos p v hv

example : (1 : ℕ) ≤ 1 := le_rfl
example : Fintype.card (Axis 1) = 2 := by simp [Axis]
example : Module.finrank ℝ (Target 1) = 4 := by simp [Target]
example (r : ℕ) : Fintype.card (Axis r) = r + 1 := by simp [Axis]
example (r : ℕ) : Module.finrank ℝ (Target r) = 2 * (r + 1) := by simp [Target]

example : basisVector (0 : Point 1) (some 0) = (0, fun _ => 1) := by
  simp [basisVector, Subsingleton.elim (α := Fin 1) _ 0]

example {r : ℕ} (i : Fin r) : connection (some i) none (some i) = 1 := by
  simp [connection]

example {r : ℕ} (i : Fin r) : connection (some i) (some i) none = -1 := by
  simp [connection]

example {r : ℕ} (F : Point r → Target r) : formJet F 0 = secondForm F := rfl

example {r : ℕ} (F : Point r → Target r) (h : Isometric F) (p : Point r) (i : Axis r) :
    normalPart F p (velocity F p i) = 0 := by
  unfold Isometric at h
  simp [normalPart, h, ite_smul]

example {r : ℕ} (z : Target r) : ¬ Isometric (fun _ : Point r => z) := by
  intro h
  simpa [velocity] using h 0 none none

open HyperbolicSpace.Annulus
example (u θ : ℝ) :
    angularSolve (fun _ => 0) (fun p => Real.sin p.2) (u,θ) = 1 - Real.cos θ := by
  simp [angularSolve, angularPrimitive, integral_sin]

example (p v w : Point 0) : HyperbolicSpace.metric p v w = v.1 * w.1 := by
  simp [HyperbolicSpace.metric]

example {r : ℕ} {F : Point r → Target r} (h : Isometric F) (p : Point r) :
    Function.Injective (fderiv ℝ F p) := injective_derivative h p

namespace HyperbolicPlane
open Profiles

/-- The plane and radius quantifiers have simultaneous witnesses, even
when the plane is translated away from the origin. -/
theorem plane_test (b : Ambient) :
    ∃ E : AffineSubspace ℝ Ambient, b ∈ E ∧ Module.finrank ℝ E.direction = 2 ∧
      InTube E 1 (fun _ => b) := by
  refine ⟨AffineSubspace.mk' b (LinearMap.range horizontal), AffineSubspace.self_mem_mk' _ _,
    ?_, fun _ => ⟨b, AffineSubspace.self_mem_mk' _ _, by simp⟩⟩
  rw [AffineSubspace.direction_mk']
  exact horizontal_rank

example (b : Ambient) : ¬ RealizesPlane (fun _ => b) := by
  intro h
  exact nonplanar h.1 h.2.2.2 _ horizontal_rank (by simp)

example (E : AffineSubspace ℝ Ambient) (F : Surface) : ¬ InTube E 0 F := by
  intro h
  obtain ⟨_, _, hd⟩ := h 0
  exact (not_lt_of_ge dist_nonneg) hd

example (F : Surface) : IndependentC.Congruent (Set.range F) (Set.range F) := by
  by_contra hn
  exact (congruence_agrees _ _).mpr hn (IsometryEquiv.refl _) (Set.image_id _)

example (s : Seed) (c : ℝ) : gamma s c 0 = 0 := by simp [gamma]

example (s : Seed) (c : ℝ) : transverseAmplitude s c 0 = Real.sqrt (1 - s.b^2) := by
  simp [transverseAmplitude]

example (p : Plane) : horizontal p 2 = 0 ∧ horizontal p 3 = 0 := ⟨rfl, rfl⟩

example (x : Ambient) : Fermi.tangent (fun _ => x) (1,0) 0 = 0 := by
  simp [Fermi.tangent]

example (x : Ambient) : Fermi.radialDerivative (fun _ => x) 0 (0,1) = 0 := by
  unfold Fermi.radialDerivative Fermi.tangent
  simp

end HyperbolicPlane

/-! The independent formulation and the strict-width domain of Lemma 9.1. -/
example : IndependentRibbons.lemma91 := Manuscript.agreementRibbon.mp Manuscript.flatRibbons
example : IndependentRibbons.ribbonPrerequisites := Manuscript.RibbonReview.prerequisites
example : ∃ v₀ δ : ℝ, Manuscript.validWidth v₀ ∧ 0 < δ ∧ δ < v₀ := by
  obtain ⟨v₀, hw⟩ := Manuscript.validWidth_exists
  exact ⟨v₀, v₀ / 2, hw, half_pos hw.1, half_lt_self hw.1⟩

/-! The earlier fully constructed family witnesses the joint hypotheses
of the general correction proposition, independently of the new planar family. -/
open HyperbolicPlane HyperbolicPlane.Profiles in
example : ∃ (g : HyperbolicPlane.Tensor) (F : Family) (L₀ : ℕ),
    Manuscript.TailSmooth F L₀ ∧ CorrectionData g F L₀ ∧ RealError g F L₀ := by
  obtain ⟨twist,c,hadm,hinv⟩ := differentialInverse exampleSeed (frameChoice exampleSeed)
  let E := (frameChoice exampleSeed).frameAt c
  let A := constructed exampleSeed twist c E
  have ha : Approximates exampleSeed twist c E A := constructed_approximates _ _ _ _ hadm
  have hb (L : ℕ) (_h : 4 ≤ L) := (ha L (by omega)).2
  refine ⟨HyperbolicPlane.Profiles.target exampleSeed c, fun L N => A.F (L+4) N, 0, ?_,
    correctionData_of_bounds_and_inverse _ _ _ (target_uniformStripBounds _ _) hb hinv,
    realError_of_bounds hb⟩
  exact fun L _ => ⟨1, fun N hN => ((ha (L+4) (by omega)).1 N hN).smooth⟩

open IndependentApproximation in
example : ∃ χ lam : ℝ → ℝ, cutoff χ ∧ balanced lam := by
  obtain ⟨χ,hχ⟩ := exists_cutoff
  exact ⟨χ, balanceRoot, hχ, balanceRoot_balanced⟩

example : IndependentApproximation.Proposition31 := Manuscript.agreementSeries.mp Manuscript.approximation

example : IndependentCorrection.proposition61 :=
  Manuscript.agreementCorrection.mp Manuscript.analyticTail

open IndependentApproximation in
example : ∃ (P : ℕ → ℕ → Expansion) (χ lam : ℝ → ℝ), cutoff χ ∧ balanced lam ∧
    Manuscript.MeetsEstimates (1/2) 1 χ lam P ∧ Manuscript.StableGraph (fun L N => (P L N).F) := by
  obtain ⟨χ,hχ⟩ := exists_cutoff
  obtain ⟨lam,hl⟩ := exists_balanced
  have hc : (0:ℝ) < 1/2 := by norm_num
  have hc1 : (1:ℝ)/2 < 1 := by norm_num
  obtain ⟨P,hP⟩ := Manuscript.approximation _ hc hc1 χ hχ lam hl 1 zero_lt_one
  exact ⟨P,χ,lam,hχ,hl,hP,Manuscript.projection _ hc hc1 _ hχ _ hl _ zero_lt_one P hP⟩

open HyperbolicPlane HyperbolicPlane.Profiles.Planar in
example : ∃ (s : Seed) (Ω : ℝ), 0 < Ω ∧ StrongTwist (Data s (1/2) Ω) ∧
    let F := (constructed s Ω (1/2) normalFrame).F
    IndependentInverse.typeConclusion F ∧ HasUniformInverse F ∧
    Manuscript.TailSmooth F 4 ∧ CorrectionData (target s (1/2)) F 4 ∧
      RealError (target s (1/2)) F 4 := by
  obtain ⟨χ,hχ⟩ := IndependentApproximation.exists_cutoff
  have hc : (0:ℝ) < 1/2 := by norm_num
  have hc1 : (1:ℝ)/2 < 1 := by norm_num
  obtain ⟨Ω,hΩ,ht,ha,hi,hf⟩ := joint (makeSeed hχ) (1/2) hc hc1
  exact ⟨makeSeed hχ,Ω,hΩ,ht,(Profiles.agreementFinite _).mp hf,hi,analytic_inputs hc hc1 ha hi⟩

open HyperbolicPlane HyperbolicPlane.Profiles.Planar in
example (s : Seed) (c : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    ∃ Ω > (0:ℝ), IndependentInverse.inverseConclusion (constructed s Ω c normalFrame).F ∧
      IndependentInverse.typeConclusion (constructed s Ω c normalFrame).F := by
  obtain ⟨Ω,hΩ,_,_,hi,hf⟩ := joint s c hc hc1
  exact ⟨Ω,hΩ,(Manuscript.agreementInverse _).mp hi,(Profiles.agreementFinite _).mp hf⟩

namespace Manuscript.Seeley

example : IndependentRelative.extension := extension_agrees.mp extension

example : Smooth 0 1 (fun _ => 1) := ⟨contDiffOn_const, fun _ _ => rfl⟩

example (θ : ℝ) :
    extend zero_lt_one (fun _ => 1) (0,θ) = 1 ∧
    extend zero_lt_one (fun _ => 1) (1,θ) = 1 ∧
    extend zero_lt_one (fun _ => 1) (2,θ) = 1 := by
  have h := (extend_spec zero_lt_one).1 (fun _ => 1)
    ⟨contDiffOn_const, fun _ _ => rfl⟩
  have h₀ := h.1 (show ((0:ℝ),θ) ∈ band 0 1 from mem_band.mpr ⟨le_rfl,zero_le_one⟩)
  have h₁ := h.1 (show ((1:ℝ),θ) ∈ band 0 1 from mem_band.mpr ⟨zero_le_one,le_rfl⟩)
  refine ⟨h₀,h₁,?_⟩
  simpa using (h.2.2.2 (0,θ)).trans h₀

end Manuscript.Seeley
open Manuscript.Annular in
example (N : ℕ) (U τ : ℝ) (ht : 0 < τ) : nearOne U N τ (fun _ => 1) := by
  refine ⟨contDiffOn_const,fun j _ u _ => ?_⟩
  have he (n : ℕ) : iteratedDerivWithin n (fun _ : ℝ => (0:ℝ)) (Set.Icc 0 U) = 0 := by
    induction n with
    | zero => rw [iteratedDerivWithin_zero]; rfl
    | succ n ih => funext x; rw [iteratedDerivWithin_succ,ih]; simp
  simp [he,ht]

open Manuscript.Hamilton in
example (x : ℕ → ℝ) : cut 0 x 0 = x 0 ∧ cut (1/2) x 1 = 0 ∧ cut 1 x 1 = x 1 := by
  norm_num [cut_apply]

example : IndependentRelative.Hamilton.metricSubmersion.{0,0,0,0} :=
  Manuscript.Hamilton.submersion_agrees.mp Manuscript.Hamilton.submersion

example (n : ℕ) : Manuscript.Cyclic.HasCycle (n+1) :=
  Manuscript.Cyclic.hasCycle_of_transition n (Blocks.canTransition_of_core Warp.canCore)

open HyperbolicSpace Manuscript
open scoped ContDiff
example (H : Proposition103) :
    ∃ F : Point 1 → Target 1, ContDiff ℝ ∞ F ∧ Isometric F ∧ BoundedForm F :=
  theoremB_cyclic H 1 le_rfl
example (H : Proposition103) :
    ∃ F : Point 2 → Target 2, ContDiff ℝ ∞ F ∧ Isometric F ∧ BoundedForm F :=
  theoremB_cyclic H 2 (by decide)

example : IndependentRelative.relativeAnnulus :=
  Manuscript.Relative.relative_agrees.mp Manuscript.Relative.relative

example : IndependentRibbons.lemma101 := agreementFlat.mp flatAnnulus
example : IndependentRibbons.remark102 := agreementCylinder.mp cylinder
example : IndependentRibbons.proposition103 := agreementWarped.mp warped

example : ∃ F : Point 1 → Target 1, ContDiff ℝ ∞ F ∧ Isometric F ∧ BoundedForm F :=
  Manuscript.theoremB 1 le_rfl
example : ∃ F : Point 2 → Target 2, ContDiff ℝ ∞ F ∧ Isometric F ∧ BoundedForm F :=
  Manuscript.theoremB 2 (by decide)

/-- The simultaneous hypotheses on the reference immersion of Lemma 8.3
are realized on every nontrivial closed annulus. -/
example (a b : ℝ) (hab : a < b) :
    ∃ Z : Manuscript.Relative.Plane → Manuscript.Relative.Ambient,
      Manuscript.Relative.smoothCylinder a b Z ∧ Manuscript.Relative.equivariant a b Z ∧
      Manuscript.Relative.immersion a b Z ∧ Manuscript.Relative.regular a b Z := by
  obtain ⟨v,hw⟩ := Manuscript.validWidth_exists
  have hr := flatRibbons v hw (v/2) (half_pos hw.1) (half_lt_self hw.1) 0
    ⟨le_rfl, by positivity⟩
  refine ⟨Manuscript.bent (v/2) 0,Join.cylinder_of_periodic hr.1 hr.2.1,
    Join.equivariant_of_global hr.2.2.1,?_,?_⟩
  · intro p hp
    rw [Join.within_deriv hab hr.1 (fun _ _ => rfl) hp]
    exact (hr.2.2.2.2 p).2.1
  · exact (Join.regular_iff hab hr.1 (fun _ _ => rfl) (fun p _ => (hr.2.2.2.2 p).1)).mpr
      (fun p _ => Join.reference_valid hr p)

noncomputable section
open Set Filter Topology
namespace Manuscript.Hamilton

/-- The real line with its constant norm grading retracts from the sequence
space by placing its entry at zero. -/
theorem real_tame : tameSpace.{0,0} (fun _ => normSeminorm ℝ ℝ) := by
  let i : ℝ →ₗ[ℝ] (ℕ → ℝ) := LinearMap.single ℝ (fun _ : ℕ => ℝ) 0
  have hentry (x : ℝ) (n : ℕ) : HasSum
      (fun j : ℕ => Real.exp ((n : ℝ) * j) * ‖i x j‖) ‖x‖ := by
    simpa [i] using (hasSum_single (f := fun j : ℕ =>
      Real.exp ((n : ℝ) * j) * ‖i x j‖) 0 (fun j hj => by simp [i,Pi.single_eq_of_ne hj]))
  refine ⟨inferInstance,inferInstance,inferInstance,inferInstance,?_,fun _ _ _ _ => le_rfl,
     ℝ,inferInstance,inferInstance,inferInstance,i,fun x => x 0,
     fun x n => (hentry x n).summable,fun x => ?_,fun x y _ _ c => rfl,
     ⟨0,0,fun n _ => ⟨1,one_pos,fun x => ?_⟩⟩,
     ⟨0,0,fun n _ => ⟨1,one_pos,fun x hx => ?_⟩⟩⟩
  · rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf, iInf_const, coe_normSeminorm,
      comap_norm_nhds_zero]
  · simp [i]
  · rw [weight,(hentry x n).tsum_eq,one_mul]; exact le_rfl
  · simpa [weight] using ((hx n).le_tsum 0 (fun j _ =>
      mul_nonneg (Real.exp_pos _).le (norm_nonneg _)))

/-- Simultaneous, nonzero example for every hypothesis of the submersion theorem. -/
theorem identity_test :
    let p := fun _ : ℕ => normSeminorm ℝ ℝ
    tameSpace.{0,0} p ∧ IsOpen (univ : Set ℝ) ∧ (1 : ℝ) ∈ univ ∧
    smoothTameOn (fun n x => p n x) (fun n x => p n x) univ (fun x => x) ∧
    (∃ (W : Set ℝ) (R : ℝ × ℝ → ℝ), IsOpen W ∧ (1 : ℝ) ∈ W ∧ W ⊆ univ ∧
      smoothTameOn (fun n t => p n t.1 + p n t.2) (fun n x => p n x) (W ×ˢ univ) R ∧
      ∀ q ∈ W, IsLinearMap ℝ (fun d => R (q,d)) ∧
        ∀ d, hasVariation (fun x => x) q (R (q,d)) d) := by
  have ht := real_tame
  refine ⟨ht,isOpen_univ,mem_univ _,smoothTameOn_of_smoothTo ht ht
    (fun n => SmoothTo.id n ht isOpen_univ),univ,Prod.snd,isOpen_univ,mem_univ _,subset_rfl,?_,?_⟩
  · exact smoothTameOn_of_smoothTo (ht.prod ht) ht (f := (LinearMap.snd ℝ ℝ ℝ : ℝ × ℝ → ℝ))
      (fun n => SmoothTo.linear n (ht.prod ht) ht (LinearMap.snd ℝ ℝ ℝ)
        ⟨0,0,fun _ _ => ⟨1,one_pos,fun x => by
          change ‖x.2‖ ≤ 1 * (‖x.1‖ + ‖x.2‖)
          simp⟩⟩ (isOpen_univ.prod isOpen_univ))
  · intro q _
    refine ⟨⟨fun _ _ => rfl,fun _ _ => rfl⟩,fun d => ?_⟩
    exact tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      change t ≠ 0 at ht
      simp [smul_eq_mul,ht])

end Manuscript.Hamilton

example : IndependentEight.Hamilton.theorem81.{0,0} :=
  Manuscript.Hamilton.theorem81_agrees.mp Manuscript.Hamilton.submersion

example : IndependentEight.Annulus.theorem82 :=
  Manuscript.Seeley.theorem82_agrees.mp Manuscript.Seeley.extension

example : IndependentEight.Annulus.lemma83 :=
  Manuscript.Relative.lemma83_agrees.mp Manuscript.Relative.relative

namespace Manuscript.GeometryTest
open HyperbolicPlane HyperbolicPlane.Preliminaries HyperbolicPlane.Profiles.Planar

/-- One family simultaneously realizes all the hypotheses for reconstruction
on the entire plane, including a negative determinant of Q. -/
theorem whole_patch :
    ∃ F : HyperbolicPlane.Surface, ContDiff ℝ ∞ F ∧
      ∀ p : HyperbolicPlane.Plane, Function.Injective (fderiv ℝ F p) ∧ FullRank F p ∧ Profiles.detQ F p < 0 := by
  obtain ⟨χ,hχ⟩ := IndependentApproximation.exists_cutoff
  have hc : (0:ℝ) < 1/2 := by norm_num
  have hc' : (1:ℝ)/2 < 1 := by norm_num
  obtain ⟨Ω,hΩ,ht,ha,hg,_⟩ := inputs hc hc' hχ
  let g := Data (makeSeed hχ) (1/2) Ω
  have had := admissible (makeSeed hχ) hΩ hc hc'
  obtain ⟨J,h⟩ := signed_margins hc hc' ha (half_pos (leadingMargin_pos g had))
    (planar_separation g had ht) (angularOrder (makeSeed hχ) (1/2) Ω hc hc' hΩ ht).1
  obtain ⟨d,hd,n,hn⟩ := h 4 le_rfl
  obtain ⟨ε,hε,hg⟩ := hg
  obtain ⟨m,hm,hg⟩ := hg 4 (by decide)
  let N := max n m
  have hN : 1 ≤ N := hm.trans (le_max_right ..)
  have h0 : IndependentGraph.Allowed ε 0 := by
    refine ⟨contDiff_const,fun p => ?_⟩
    simp [hε.le]
  have hi := (hg N (le_max_right ..) 0 h0).1.2.1
  rw [add_zero] at hi
  refine ⟨_,((ha 4 (by decide)).1 N hN).smooth,fun p => ?_⟩
  obtain ⟨h₁,h₂,_⟩ := hn N (le_max_left ..) p
  refine ⟨hi p,FrameGeometry.fullRank (hi p) ?_,neg_pos.mp (hd.trans_le h₂)⟩
  rw [FrameGeometry.double_delta] at h₁
  exact right_ne_zero_of_mul (abs_pos.mp (hd.trans_le h₁))

end Manuscript.GeometryTest

namespace HyperbolicPlane.Preliminaries

/-- At a rank-one map the algebraic remainder in the Gram formula need
not be orthogonal. The immersion hypothesis in normalPart_mem matters. -/
theorem singular_remainder (v : Ambient) (hv : v ≠ 0) (p : Plane) :
    let F : Surface := fun q => q.1 • v
    ¬ Function.Injective (fderiv ℝ F p) ∧
    Gauss.normalPart F p v = v ∧ Gauss.normalPart F p v ∉ normal F p := by
  let F : Surface := fun q => q.1 • v
  have h : ∀ z : Plane, fderiv ℝ F p z = z.1 • v := by
    intro z
    unfold F
    rw [((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).smul_const v).fderiv]
    rfl
  have h₀ : partialD 0 F p = v := by simp [partialD,h]
  have h₁ : partialD 1 F p = 0 := by simp [partialD,h]
  have he : Gauss.normalPart F p v = v := by
    simp [Gauss.normalPart, Gauss.raise, Gauss.det, Gauss.induced, h₀, h₁]
  refine ⟨fun hi => ?_,he,?_⟩
  · have hx := hi (show fderiv ℝ F p (0,1) = fderiv ℝ F p (0,0) by simp [h])
    simp at hx
  · rw [he,mem_normal]
    intro ho
    have horth : inner ℝ v (partialD 0 F p) = 0 := ho 0
    rw [h₀] at horth
    exact hv (inner_self_eq_zero.mp horth)

end HyperbolicPlane.Preliminaries

/- The strengthened intermediate conclusions have actual instances. -/
open HyperbolicPlane.Profiles.Planar Filter in
example : ∃ (s : Seed) (Ω : ℝ) (L : ℕ) (C : ℝ), 0 < Ω ∧ 4 ≤ L ∧ 0 < C ∧
    ∀ m : ℕ, ∃ N ≥ m, ∃ F,
      CorrectedGraph s (1/2) (constructed s Ω (1/2) normalFrame) L N C F := by
  obtain ⟨χ,hχ⟩ := IndependentApproximation.exists_cutoff
  obtain ⟨Ω,hΩ,_,L,hL,C,hC,h⟩ :=
    Manuscript.all_large_frequencies (c := 1/2) (by norm_num) (by norm_num) hχ
  exact ⟨makeSeed hχ,Ω,L,C,hΩ,hL,hC,fun m => ((eventually_ge_atTop m).and h).exists⟩

example : ∃ δ > (0:ℝ), Manuscript.Join.localStep δ := by
  obtain ⟨v,hv⟩ := Manuscript.validWidth_exists
  have hp := half_pos hv.1
  exact ⟨v/2,hp,Manuscript.Join.one_period_unconditional hv hp (half_lt_self hv.1)⟩

namespace Manuscript.Seeley

example : ∃ E, Extends 0 1 E ∧ ∀ t θ : ℝ,
    deriv (fun x => E (fun p => Real.sin p.2) (t,x)) θ =
      E (fun p => Real.cos p.2) (t,θ) := by
  obtain ⟨E,he,hd⟩ := extension_tangential 0 1 zero_lt_one
  have hs : Smooth 0 1 (fun p => Real.sin p.2) :=
    ⟨contDiff_snd.sin.contDiffOn,fun p _ => Real.sin_add_two_pi p.2⟩
  refine ⟨E,he,fun t θ => ?_⟩
  simpa only [iteratedDeriv_one,Real.deriv_sin] using hd _ hs 1 t θ

end Manuscript.Seeley

open Manuscript.Cyclic in
example : ∃ (G : Point 1 → Target 1) (v : Target 1),
    BoundedForm (glue (width 1) G (P (Q 0) v)) := by
  obtain ⟨_,_,_,_,_,G,v,_,_,_,hb,_⟩ := complete_strip 0 Manuscript.warped
  exact ⟨G,v,hb⟩
