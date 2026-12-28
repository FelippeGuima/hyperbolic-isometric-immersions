import Manuscript.Prescribe.Metric

/-! Continue the flat map supplied by Lemma 10.1 across the two attachment
circles using the unit-profile collars. This also compares all boundary jets
needed in the second application of the relative theorem. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff Real
open HyperbolicSpace.Annulus

namespace Manuscript.Prescribe

structure Base where
  T : ℝ
  δ : ℝ
  r : ℝ
  Z : Surface
  hr : 0 < r
  hrT : 2*r < T
  smooth : ContDiff ℝ ∞ Z
  period : IsPeriodic Z
  equiv : IsEquivariant Z
  valid : ∀ p ∈ Relative.strip 0 T, Join.validAt Z p
  left : ∀ p : Plane, p.1 < r → Z p = collar δ 0 0 one one p
  right : ∀ p : Plane, T-r < p.1 → Z p = collar δ T 1 one one p

theorem Base.pos (b : Base) : 0 < b.T := by linarith [b.hr,b.hrT]

variable {J Z : Surface} {T δ : ℝ}

theorem valid_of_flat (hT : 0 < T) (h : ContDiff ℝ ∞ Z)
    (e : EqOn J Z (Annular.strip T)) (hf : Annular.flatOn T J) (hn : Annular.nondegenerateOn T J) :
    ∀ p ∈ Relative.strip 0 T, Join.validAt Z p := by
  have hs : UniqueDiffOn ℝ (Annular.strip T) := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hd {A B : Surface} (ha : ContDiff ℝ ∞ B) (he : EqOn A B (Annular.strip T))
      {p : Plane} (hp : p ∈ Annular.strip T) :
      fderivWithin ℝ A (Annular.strip T) p = fderiv ℝ B p := by
    rw [fderivWithin_congr he (he hp),fderivWithin_eq_fderiv (hs p hp)
      (ha.differentiable (by simp) p)]
  have eu : EqOn (Annular.radial T J) (du Z) (Annular.strip T) :=
    fun _ hp => by rw [Annular.radial, hd h e hp]; rfl
  have ea : EqOn (Annular.angular T J) (da Z) (Annular.strip T) :=
    fun _ hp => by rw [Annular.angular, hd h e hp]; rfl
  intro p hp
  have hp' : p ∈ Annular.strip T := ⟨hp,mem_univ _⟩
  constructor
  · have hm := (hf.2 p hp').1
    unfold Annular.flatMetricOn at hm
    rw [hd h e hp'] at hm
    exact hm
  · have hu := hd (du_smooth h) eu hp'
    have ha := hd (da_smooth h) ea hp'
    have hm := hn p hp'
    simp only [Annular.normal,Annular.radial,Annular.angular] at hm hu ha
    rw [hu,ha,hd h e hp'] at hm
    exact hm

theorem base_exists (h : Lemma101) : Nonempty Base := by
  obtain ⟨v₀,hw⟩ := validWidth_exists
  let δ := v₀/2
  have hδ : 0 < δ := half_pos hw.1
  obtain ⟨M,hM,J,hp,he,hf,hn,s,hs,hsT,hL,hR⟩ := h _ hw _ hδ (half_lt_self hw.1)
  let T := M * (2*π*δ)
  change s < T at hsT
  let r := min (s/3) (1/2)
  have hr : 0 < r := by unfold r; positivity
  have hrs : r ≤ s/3 := min_le_left ..
  have hrh : r ≤ 1/2 := min_le_right ..
  have hT : 2*r < T := by linarith
  let A := collar δ 0 0 one one
  let B := collar δ T 1 one one
  let Z : Surface := fun p => if p.1 < 0 then A p else if T < p.1 then B p else J p
  have ez : EqOn J Z (Annular.strip T) := fun p h => by
    simp only [Z,if_neg h.1.1.not_gt,if_neg h.1.2.not_gt]
  have el (p : Plane) (hh : p.1 < r) : Z p = A p := by
    by_cases ha : p.1 < 0
    · exact if_pos ha
    have hb : p.1 ∈ Icc 0 T := ⟨le_of_not_gt ha,by linarith⟩
    rw [← ez (show p ∈ Annular.strip T from ⟨hb,mem_univ _⟩)]
    exact (hL p.1 hb (by linarith) p.2).trans
      (collar_first hδ (show |p.1| ≤ 1/2 by rw [abs_of_nonneg hb.1]; linarith) p.2).symm
  have er (p : Plane) (hh : T-r < p.1) : Z p = B p := by
    by_cases hb : T < p.1
    · simp only [Z,if_neg (show ¬p.1 < 0 by linarith), if_pos hb]
    have ha : p.1 ∈ Icc 0 T := ⟨by linarith,le_of_not_gt hb⟩
    rw [← ez (show p ∈ Annular.strip T from ⟨ha,mem_univ _⟩)]
    have hx : |p.1-T| ≤ 1/2 := by rw [abs_of_nonpos (sub_nonpos.mpr ha.2)]; linarith
    exact (hR p.1 ha (show T-s < p.1 by linarith) p.2).trans
      (collar_last hδ M hx p.2).symm
  have hZ : ContDiff ℝ ∞ Z := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hl : p.1 < r
    · have ha : ContDiff ℝ ∞ A := collar_smooth contDiff_const contDiff_const _ _ _
      apply ha.contDiffAt.congr_of_eventuallyEq
      filter_upwards [continuousAt_fst.eventually (gt_mem_nhds hl)] with q hq using el q hq
    by_cases hu : T-r < p.1
    · have hb : ContDiff ℝ ∞ B := collar_smooth contDiff_const contDiff_const _ _ _
      apply hb.contDiffAt.congr_of_eventuallyEq
      filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hu)] with q hq using er q hq
    have hmem : Annular.strip T ∈ 𝓝 p := by
      filter_upwards [continuousAt_fst.eventually (Icc_mem_nhds
        (show 0 < p.1 by linarith) (show p.1 < T by linarith))] with q hq
      exact ⟨hq,mem_univ _⟩
    apply ((hf.1 p (mem_of_mem_nhds hmem)).contDiffAt hmem).congr_of_eventuallyEq
    filter_upwards [hmem] with q hq using (ez hq).symm
  refine ⟨⟨T,δ,r,Z,hr,hT,hZ,?_,?_,valid_of_flat (by linarith) hZ ez hf hn,el,er⟩⟩
  · intro u t
    change Z (u,t+2*π) = Z (u,t)
    simp only [Z]
    split_ifs with hl hu
    · exact collar_periodic _ _ _ _ _ u t
    · exact collar_periodic _ _ _ _ _ u t
    · exact hp u ⟨le_of_not_gt hl, le_of_not_gt hu⟩ t
  · rintro ⟨u,t⟩ i
    change Z (u,-t) i = reflectionSign i * Z (u,t) i
    simp only [Z]
    split_ifs with hl hu
    · exact collar_equivariant δ 0 0 one one (u,t) i
    · exact collar_equivariant δ T 1 one one (u,t) i
    · rw [he u ⟨le_of_not_gt hl, le_of_not_gt hu⟩ t]
      fin_cases i <;> simp [HyperbolicSpace.Ribbon.reflect4,reflectionSign]

end Manuscript.Prescribe
