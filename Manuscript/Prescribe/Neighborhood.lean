import Manuscript.Prescribe.Defect

/-! Uniform convergence on the annulus, including all lifted angles. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff Real
open HyperbolicSpace.Annulus
namespace Manuscript.Prescribe

variable {ι : Type} {L : Filter ι} {T ε : ℝ}

theorem JetLimit.near {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : ι → Plane → Y} {f g : Plane → Y}
    (h : JetLimit L F f) (hT : 0 < T) (k : ℕ) (hε : 0 < ε)
    (hp : ∀ i, IsPeriodic (F i)) (hf : IsPeriodic f) (he : EqOn g f (Relative.strip 0 T)) :
    ∀ᶠ i in L, Relative.near 0 T k ε (F i) g := by
  let K := Icc 0 T ×ˢ Icc (0:ℝ) (2*π)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  filter_upwards [h.smooth, (eventually_all_finset (Finset.range (k+1))).mpr
    (fun n _ => h.uniform hK hε n)] with i hi hb
  intro n hn p hp'
  rw [iteratedFDerivWithin_congr he hp',iteratedFDerivWithin_eq_iteratedFDeriv
    (Relative.strip_uniqueDiff hT) (contDiffAt_infty.mp hi.contDiffAt n) hp',
    iteratedFDerivWithin_eq_iteratedFDeriv (Relative.strip_uniqueDiff hT)
      (contDiffAt_infty.mp h.limitSmooth.contDiffAt n) hp']
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos p.2 0
  rw [zero_add] at hm
  have h' := hb n (Finset.mem_range.mpr <| Nat.lt_succ_of_le hn)
    (p.1,p.2-m • (2*π)) ⟨hp',Ico_subset_Icc_self hm⟩
  simpa only [(Join.jets_periodic (hp i) n p.1).sub_zsmul_eq,
    (Join.jets_periodic hf n p.1).sub_zsmul_eq] using h'

theorem JetLimit.immersion {F : ι → Surface} {f : Surface}
    (h : JetLimit L F f) (hT : 0 < T) (hp : ∀ i, IsPeriodic (F i))
    (hi : ∀ p ∈ Relative.strip 0 T, Function.Injective (fderiv ℝ f p)) :
    ∀ᶠ i in L, Relative.immersion 0 T (F i) := by
  let K := Icc 0 T ×ˢ Icc (0:ℝ) (2*π)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hb : ∀ᶠ i in L, ∀ p ∈ K, Function.Injective (fderiv ℝ (F i) p) := by
    apply uniform_compact hK (fun q => Function.Injective (fderiv ℝ (F q.1) q.2))
    intro p hp
    exact (h.derivMap.value p).eventually
      (ContinuousLinearMap.isOpen_injective.eventually_mem (hi p hp.1))
  filter_upwards [h.smooth,hb] with i hs hi'
  intro p hpp
  rw [Join.within_deriv hT hs (fun _ _ => rfl) hpp]
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos p.2 0
  rw [zero_add] at hm
  have h' := hi' (p.1,p.2-m • (2*π)) ⟨hpp,Ico_subset_Icc_self hm⟩
  simpa only [(Join.derivative_periodic (hp i) p.1).sub_zsmul_eq] using h'

namespace Base
variable (b : Base) {R W : ι → Profile}

theorem eventual_data (hr : JetLimit L R one) (hw : JetLimit L W one)
    (k : ℕ) (hε : 0 < ε) :
    ∀ᶠ i in L, Relative.immersion 0 b.T (b.patch (R i) (W i)) ∧
      Relative.near 0 b.T k ε (b.patch (R i) (W i)) b.Z ∧
      Relative.near 0 b.T k ε (b.defect (R i) (W i)) 0 := by
  have hs := b.patch_limit hr hw
  rw [b.patch_one] at hs
  exact (hs.immersion b.pos (fun i => b.patch_periodic _ _)
    (fun p hp => (b.valid p hp).1.injective)).and
      ((hs.near b.pos k hε (fun i => b.patch_periodic _ _) b.period (fun _ _ => rfl)).and
        ((b.defect_limit hr hw).near b.pos k hε
          (fun i => b.defect_periodic _ _) (b.defect_periodic one one) b.defect_one.symm))

end Base
end Manuscript.Prescribe
