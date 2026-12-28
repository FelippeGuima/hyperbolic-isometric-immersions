import HyperbolicSpace.Definitions
import Manuscript.Ancillary.Uniform

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! Uniform formulation of the last two paragraphs of §11. The same
initial immersion works on one enlarged strip, and the compact-quotient
estimate also applies directly to its covariant derivatives. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff Real
open HyperbolicSpace HyperbolicSpace.Blocks
namespace Manuscript.Cyclic

variable {r : ℕ} {G F : Point r → Target r} {p : Point r}

theorem formJet_congr (e : F =ᶠ[𝓝 p] G) (j : ℕ) (I : Fin (j+2) → Axis r) :
    formJet F j I p = formJet G j I p := by
  have hv {q : Point r} (e' : F =ᶠ[𝓝 q] G) (i : Axis r) : velocity F q i = velocity G q i :=
    DFunLike.congr_fun (e'.fderiv_eq (𝕜 := ℝ)) _
  have hn {q : Point r} (e' : F =ᶠ[𝓝 q] G) : normalPart F q = normalPart G q := by
    funext w
    simp only [normalPart,hv e']
  induction j generalizing p with
  | zero =>
    have he : (fun q => velocity F q (I 1)) =ᶠ[𝓝 p] (fun q => velocity G q (I 1)) :=
      e.eventually_nhds.mono fun q eq => hv eq _
    simp only [formJet,secondForm,hn e,he.fderiv_eq]
  | succ j ih =>
    have he : formJet F j (Fin.tail I) =ᶠ[𝓝 p] formJet G j (Fin.tail I) :=
      e.eventually_nhds.mono fun q eq => ih eq _
    simp only [formJet,nabla,hn e,he.fderiv_eq,ih e]

open private pick assemble axialPair angularPair coord orbit from HyperbolicSpace.Change

/-- The active and passive blocks of the same strip witness. -/
theorem strip_witness_blocks (n : ℕ) (H : CanTransition) :
    ∃ a > (0:ℝ), ∃ (G : Point (n+1) → Target (n+1)) (v : Target (n+1)),
      (∃ V : HyperbolicSpace.Annulus.Surface, ∀ p, G p =
        blockMap (n+1) (fun i => Option.casesOn (motive := fun _ => Pair) i
          ![V (p.1,p.2 0) 2, V (p.1,p.2 0) 3]
          (fun j => if j = 0 then ![V (p.1,p.2 0) 0,V (p.1,p.2 0) 1]
            else circle (a * scale j) 0 p.1 (p.2 j)))) ∧
      (∀ p, p.1 ∈ Icc 0 (width (n+1)) → ContDiffAt ℝ ∞ G p) ∧
      (∀ p, p.1 ∈ Icc 0 (width (n+1)) → ∀ i j,
        inner ℝ (velocity G p i) (velocity G p j) = if i = j then 1 else 0) ∧
      (∀ p : Point (n+1), p.1 = 0 → ∀ᶠ q in 𝓝 p, G (D (n+1) (width (n+1)) q) = P (Q n) v (G q)) ∧
      Periods (periods a) G := by
  let L := width (n+1)
  have hL := width_pos n
  have hpos : ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a := self_mem_nhdsWithin
  obtain ⟨a,ha,F,v,w,hs,hm,hper,hb,hc⟩ :=
    (hpos.and (H (passive n) (passive_nonneg n) 0 L hL)).exists
  let J : Point (n+1) → Space (n+1) := piece a F
  let V := displacement n a + translation n w - turn n (translation n v)
  refine ⟨a,ha,
    blockMap _ ∘ J,blockMap _ V,⟨F,?_⟩,?_,?_,?_,piece_periodic ha hper⟩
  · intro p
    apply congrArg (blockMap (n+1))
    funext i
    cases i with
    | none =>
      funext k
      fin_cases k <;> rfl
    | some j =>
      by_cases hj : j = 0
      · simp only [hj, J, piece, assemble, if_true]
        funext k
        fin_cases k
        · change (-1:ℝ)^0 * F (p.1,p.2 0) 0 = F (p.1,p.2 0) 0
          simp
        · rfl
      · simp only [J, piece, assemble, if_neg hj]; rfl
  · intro p hp
    exact (blockMap _).contDiff.contDiffAt.comp p
      (piece_smooth a (hs (pick 0 p) hp))
  · intro p hp i j
    have hd := (blockMap _).hasFDerivAt.comp p
      ((piece_smooth a (hs (pick 0 p) hp)).differentiableAt (by simp)).hasFDerivAt
    unfold velocity J
    rw [hd.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      blockMap_inner,piece_metric ha (hs (pick 0 p) hp) (hm (pick 0 p) hp),metric_basisVector]
  · intro p hp
    have ht : Tendsto (D (n+1) L) (𝓝 p) (𝓝 (D (n+1) L p)) :=
      (D_smooth _ _).continuous.continuousAt
    have htop : (D (n+1) L p).1 = L := by rw [D_fst,hp,zero_add]
    have hlow := ((pick (0 : Fin (n+1))).continuous.tendsto p).eventually (hb (pick 0 p) hp)
    have hhigh := ((pick (0 : Fin (n+1))).continuous.tendsto _).eventually (hc (pick 0 (D (n+1) L p)) htop)
    filter_upwards [hlow,ht.eventually hhigh] with q hq hq'
    rw [Function.comp_apply,Function.comp_apply,P_apply,Q_block,← map_add]
    apply congrArg (blockMap _)
    unfold J V
    rw [piece_end hq,piece_end hq',shifted_boundary,map_add]
    abel

/-- Retain the actual horizontal periods instead of quantifying them away. -/
theorem strip_witness (n : ℕ) (H : CanTransition) :
    ∃ a > (0:ℝ), ∃ (G : Point (n+1) → Target (n+1)) (v : Target (n+1)),
      (∀ p, p.1 ∈ Icc 0 (width (n+1)) → ContDiffAt ℝ ∞ G p) ∧
      (∀ p, p.1 ∈ Icc 0 (width (n+1)) → ∀ i j,
        inner ℝ (velocity G p i) (velocity G p j) = if i = j then 1 else 0) ∧
      (∀ p : Point (n+1), p.1 = 0 → ∀ᶠ q in 𝓝 p, G (D (n+1) (width (n+1)) q) = P (Q n) v (G q)) ∧
      Periods (periods a) G := by
  obtain ⟨a,ha,G,v,_,hs⟩ := strip_witness_blocks n H
  exact ⟨a,ha,G,v,hs⟩

/-- One glued immersion has all global estimates and the explicit block form on the strip. -/
theorem complete_strip (n : ℕ) (h : Proposition103) :
    let L := width (n+1)
    ∃ η > (0:ℝ), 2*η < L ∧ ∃ a > (0:ℝ), ∃ (G : Point (n+1) → Target (n+1)) (v : Target (n+1)),
      (∃ V : HyperbolicSpace.Annulus.Surface, ∀ p, G p =
        blockMap (n+1) (fun i => Option.casesOn (motive := fun _ => Pair) i
          ![V (p.1,p.2 0) 2, V (p.1,p.2 0) 3]
          (fun j => if j = 0 then ![V (p.1,p.2 0) 0,V (p.1,p.2 0) 1]
            else circle (a * scale j) 0 p.1 (p.2 j)))) ∧
      ContDiff ℝ ∞ (glue L G (P (Q n) v)) ∧ Isometric (glue L G (P (Q n) v)) ∧
      BoundedForm (glue L G (P (Q n) v)) ∧ Periods (periods a) G ∧
      (∀ p, p.1 ∈ Ioo (-η) (L+η) → onStrip G p) ∧
      (∀ p, |p.1| < η → G (D (n+1) L p) = P (Q n) v (G p)) ∧
      (∀ (k : ℤ) p, p.1 ∈ Ioo (-η) (L+η) →
        glue L G (P (Q n) v) ((D (n+1) L ^ k) p) = (P (Q n) v ^ k) (G p)) ∧
      ∀ j : ℕ, ∃ C : ℝ, ∀ p, p.1 ∈ Icc 0 L → ∑ I, ‖formJet G j I p‖^2 ≤ C := by
  intro L
  obtain ⟨a,ha,G,v,hblock,hs,hi,hm,hp⟩ := strip_witness_blocks n (Annular.canTransition_of_warped h)
  obtain ⟨η,hη,hηL,hu⟩ := uniform_cyclic_collar ha hp hm
  have hL := width_pos n
  let F := glue L G (P (Q n) v)
  have hF : ContDiff ℝ ∞ F := smooth_glue hL hs hm
  have hI : Isometric F := isometric_glue hL hF hi hm
  have hB : BoundedForm F := bounded_glue hL
    (fun i => mul_pos Real.two_pi_pos (mul_pos ha (scale_pos i))) hF hm hp
  have he (p : Point (n+1)) (hp' : p.1 ∈ Ioo (-η) (L+η)) : F =ᶠ[𝓝 p] G := by
    filter_upwards [continuousAt_fst.eventually (Ioo_mem_nhds hp'.1 hp'.2)] with q hq
    exact glue_open_strip hη hηL hu q hq
  refine ⟨η,hη,hηL,a,ha,G,v,hblock,hF,hI,hB,hp,?_,hu,global_extension hη hηL hu,?_⟩
  · intro p hpp
    refine ⟨hF.contDiffAt.congr_of_eventuallyEq (he p hpp).symm,fun x y => ?_⟩
    rw [← (he p hpp).fderiv_eq]
    exact (isometric_iff F).mp hI p x y
  · intro j
    obtain ⟨C,hC⟩ := hB j
    refine ⟨C,fun p hp' => ?_⟩
    have he' := he p ⟨by linarith [hp'.1],by linarith [hp'.2]⟩
    simpa only [formJet_congr he' j] using hC p

theorem open_strip (n : ℕ) (h : Proposition103) :
    let L := width (n+1)
    ∃ η > (0:ℝ), 2*η < L ∧ ∃ a > (0:ℝ), ∃ (G : Point (n+1) → Target (n+1)) (v : Target (n+1)),
      Periods (periods a) G ∧
      (∀ p, p.1 ∈ Ioo (-η) (L+η) → onStrip G p) ∧
      (∀ p, |p.1| < η → G (D (n+1) L p) = P (Q n) v (G p)) ∧
      (∀ (k : ℤ) p, p.1 ∈ Ioo (-η) (L+η) →
        glue L G (P (Q n) v) ((D (n+1) L ^ k) p) = (P (Q n) v ^ k) (G p)) ∧
      ∀ j : ℕ, ∃ C : ℝ, ∀ p, p.1 ∈ Icc 0 L → ∑ I, ‖formJet G j I p‖^2 ≤ C := by
  obtain ⟨η,he,hl,a,ha,G,v,_,_,_,_,hp⟩ := complete_strip n h
  exact ⟨η,he,hl,a,ha,G,v,hp⟩

end Manuscript.Cyclic
