import Review.RecursionCharacterization
import Review.AgreementInverse

/-! The two independently proposed targets for §5, including
their hypotheses on the construction of the approximations. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Filter Set Topology
open scoped ContDiff Real RealInnerProductSpace Matrix
open HyperbolicPlane.Profiles
open HyperbolicPlane.Profiles.Planar
namespace IndependentInverse.Recursion
variable {c Ω : ℝ} {χ root : ℝ → ℝ} {b L i N : ℕ} {t : ℝ}



variable {F G : Family}

theorem inverse_transfer (he : ∀ L ≥ 2, ∀ N ≥ 1, F L N = G L N)
    (h : inverseConclusion G) : inverseConclusion F := by
  obtain ⟨q,j,hj,E,hE,A,hA,hb⟩ := h
  refine ⟨q,j,hj,E,hE,A,hA,fun L hL => ?_⟩
  obtain ⟨C,hC,n,hn,H⟩ := hb L hL
  refine ⟨C,hC,n,hn,fun N hN => ?_⟩
  rw [he L (by omega) N (hn.trans hN)]
  exact H N hN

theorem type_transfer (he : ∀ L ≥ 2, ∀ N ≥ 1, F L N = G L N)
    (h : typeConclusion G) : typeConclusion F := by
  obtain ⟨J,η,hη,hb⟩ := h
  refine ⟨J,η,hη,fun L hL => ?_⟩
  obtain ⟨n,hn,H⟩ := hb L hL
  refine ⟨n,hn,fun N hN => ?_⟩
  rw [he L (by omega) N (hn.trans hN)]
  exact H N hN

theorem joint_at_twist (h : fixedData c χ root) (hΩ : 0 < Ω) (ht : twistBound c χ root Ω)
    (hF : sectionThree c χ root Ω F) : inverseConclusion F ∧ typeConclusion F := by
  have hT := (twist_iff h hΩ).mp ht
  have he := (section_iff h hΩ F).mp hF
  exact ⟨inverse_transfer he ((Manuscript.agreementInverse _).mp
      (inverse_at_twist (seed h) h.1 h.2.1 hΩ hT)),
    type_transfer he ((agreementFinite _).mp
      (angularOrder (seed h) c Ω h.1 h.2.1 hΩ hT))⟩

theorem choose_twist (h : fixedData c χ root) : ∃ Ω > (0:ℝ), twistBound c χ root Ω := by
  obtain ⟨Ω,hΩ,hT⟩ := chooseTwist (seed h) c h.1 h.2.1
  exact ⟨Ω,hΩ,(twist_iff h hΩ).mpr hT⟩

theorem proposition51_proved (c : ℝ) (χ root : ℝ → ℝ) (F : ℝ → Family) :
    proposition51 c χ root F := by
  intro h hF
  obtain ⟨Ω,hΩ,hT⟩ := choose_twist h
  exact ⟨Ω,hΩ,(joint_at_twist h hΩ hT (hF Ω hΩ)).1⟩

theorem lemma52_proved (c : ℝ) (χ root : ℝ → ℝ) (Ω : ℝ) (F : Family) :
    lemma52 c χ root Ω F := by
  intro h hΩ hT hF
  exact (joint_at_twist h hΩ hT hF).2

theorem fixed_from_cutoff (hc : 0 < c) (hc1 : c < 1)
    (hχ : IndependentApproximation.cutoff χ) (hr : IndependentApproximation.balanced root) :
    fixedData c (IndependentApproximation.extendCutoff χ) root := by
  refine ⟨hc,hc1,hχ.extendCutoff_contDiff,hχ.extendCutoff_mem,fun _ hu => hχ.extendCutoff_left hu,
    fun _ hu => hχ.extendCutoff_right hu,hr.contDiffOn,?_⟩
  intro s hs
  obtain ⟨hp,hz⟩ := hr s hs
  exact ⟨hp,by rw [average]; exact (congrArg ((2*π)⁻¹ • ·) hz).trans (smul_zero _)⟩

theorem nonvacuous :
    ∃ χ root : ℝ → ℝ, fixedData (1/2) χ root ∧
      (∃ Ω > (0:ℝ), twistBound (1/2) χ root Ω) ∧
      ∃ F : ℝ → Family, ∀ Ω > (0:ℝ), sectionThree (1/2) χ root Ω (F Ω) := by
  obtain ⟨χ,hχ⟩ := IndependentApproximation.exists_cutoff
  have h := fixed_from_cutoff (c := 1/2) (by norm_num) (by norm_num) hχ
    IndependentApproximation.balanceRoot_balanced
  exact ⟨_,_,h,choose_twist h,family h,fun _ hΩ => constructed_section h hΩ⟩

end IndependentInverse.Recursion
