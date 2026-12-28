import Manuscript.Join.Defect
import Manuscript.Join.Segment

/-! Application of the relative theorem on the inner annulus and
continuation to the prescribed ribbons on both sides. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff Real
open HyperbolicSpace.Annulus

namespace Manuscript.Join

variable {J V Z : Surface} {p : Plane} {a b δ l k T : ℝ}

theorem periodic_zeroExtend (hs : Relative.smoothCylinder a b V) :
    IsPeriodic (Relative.zeroExtend a b V) := by
  intro u t
  by_cases h : (u,t) ∈ Relative.strip a b
  · exact (Relative.zeroExtend_eq V (p := (u,t+2*π)) h).trans
      ((hs.2 (u,t) h).trans (Relative.zeroExtend_eq V h).symm)
  · exact (Relative.zeroExtend_eq_zero V (p := (u,t+2*π)) h).trans
      (Relative.zeroExtend_eq_zero V h).symm

theorem equivariant_zeroExtend (he : Relative.equivariant a b V) :
    IsEquivariant (Relative.zeroExtend a b V) := by
  intro p i
  by_cases h : p ∈ Relative.strip a b
  · rw [Relative.zeroExtend_eq V (p := reflect p) h,Relative.zeroExtend_eq V h]
    exact (congrFun (he p h) i).trans (conjugate_coord _ _)
  · rw [Relative.zeroExtend_eq_zero V (p := reflect p) h,Relative.zeroExtend_eq_zero V h]
    simp

theorem valid_corrected (hab : a < b) (hs : ContDiff ℝ ∞ J)
    (hv : ContDiff ℝ ∞ (J + Relative.zeroExtend a b V))
    (hm : ∀ p ∈ Relative.strip a b,
      Relative.metric a b (J + V) p = Relative.metric a b J p + defect J p)
    (hr : Relative.regular a b (J + V)) :
    ∀ p ∈ Relative.strip a b, validAt (J + Relative.zeroExtend a b V) p := by
  have he : EqOn (J + V) (J + Relative.zeroExtend a b V) (Relative.strip a b) :=
    fun _ hp => by rw [Pi.add_apply,Pi.add_apply,Relative.zeroExtend_eq V hp]
  have hf (p : Plane) (hp : p ∈ Relative.strip a b) :
      flatMetric (J + Relative.zeroExtend a b V) p := by
    rw [← gram_eq_unit_iff,← metric_eq_gram hab hv he hp,hm p hp,
      metric_eq_gram hab hs (fun _ _ => rfl) hp,defect]
    abel
  exact (regular_iff hab hv he hf).mp hr

/-- Restrict the repair to [a,b] and leave the two exact outer collars in place. -/
theorem segment_of_repair (ha : 0 < a) (hab : a < b) (hb : b < T)
    (hl : flatReference δ (bent δ l)) (hk : flatReference δ (bent δ k))
    (hs : ContDiff ℝ ∞ J) (hp : IsPeriodic J) (he : IsEquivariant J)
    (hL : ∀ p : Plane, p.1 ≤ a → J =ᶠ[𝓝 p] bent δ l)
    (hR : ∀ p : Plane, b ≤ p.1 → J =ᶠ[𝓝 p] bent δ k)
    (hv : Relative.smoothCylinder a b V) (hve : Relative.equivariant a b V)
    (hz : Relative.flat a b V)
    (hm : ∀ p ∈ Relative.strip a b,
      Relative.metric a b (J + V) p = Relative.metric a b J p + defect J p)
    (hr : Relative.regular a b (J + V)) : segment δ l k T := by
  let F := J + Relative.zeroExtend a b V
  have hF : ContDiff ℝ ∞ F := hs.add (Relative.zeroExtend_smooth hab hv.1 hz)
  have h0 (p : Plane) (h : p ∉ Relative.strip a b) : F p = J p := by
    rw [show F p = J p + Relative.zeroExtend a b V p from rfl,
      Relative.zeroExtend_eq_zero V h,add_zero]
  have hl' (p : Plane) (h : p.1 < a) : F =ᶠ[𝓝 p] bent δ l := by
    refine EventuallyEq.trans ?_ (hL p h.le)
    filter_upwards [continuousAt_fst.eventually (gt_mem_nhds h)] with q hq
    exact h0 q fun hq' => (not_le.mpr hq) hq'.1
  have hr' (p : Plane) (h : b < p.1) : F =ᶠ[𝓝 p] bent δ k := by
    refine EventuallyEq.trans ?_ (hR p h.le)
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds h)] with q hq
    exact h0 q fun hq' => (not_le.mpr hq) hq'.2
  refine ⟨F,hF,?_,?_,?_,min a (T-b),lt_min ha (sub_pos.mpr hb),
    lt_of_le_of_lt (min_le_left ..) (hab.trans hb),?_,?_⟩
  · intro u t
    exact congrArg₂ (· + ·) (hp u t) (periodic_zeroExtend hv u t)
  · intro p i
    simp only [F,Pi.add_apply,he p i, equivariant_zeroExtend hve p i,mul_add]
  · intro p
    rcases lt_or_ge p.1 a with hp|hp
    · exact (reference_valid hl p).congr (hl' p hp)
    rcases lt_or_ge b p.1 with hp'|hp'
    · exact (reference_valid hk p).congr (hr' p hp')
    exact valid_corrected hab hs hF hm hr p ⟨hp,hp'⟩
  · intro u hu t
    exact (hl' (u,t) (lt_min_iff.mp hu).1).eq_of_nhds
  · intro u hu t
    exact (hr' (u,t) (show b < u by linarith [min_le_right a (T-b)])).eq_of_nhds

/-- Choose the size of the neighborhood before the two nearby ribbons. -/
theorem repair_neighborhood (H : Relative.relativeAnnulus) (ha : 0 < a) (hab : a < b)
    (hb : b < T) (hZ : flatReference δ Z) :
    ∃ n : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ (J : Surface) (l k : ℝ),
      flatReference δ (bent δ l) → flatReference δ (bent δ k) →
      ContDiff ℝ ∞ J → IsPeriodic J → IsEquivariant J →
      (∀ p : Plane, p.1 ≤ a → J =ᶠ[𝓝 p] bent δ l) →
      (∀ p : Plane, b ≤ p.1 → J =ᶠ[𝓝 p] bent δ k) →
      Relative.immersion a b J → Relative.near a b n ε J Z →
      Relative.near a b n ε (defect J) 0 → segment δ l k T := by
  have hi : Relative.immersion a b Z := by
    intro p hp
    rw [within_deriv hab hZ.1 (fun _ _ => rfl) hp]
    exact (reference_valid hZ p).1.injective
  have hr : Relative.regular a b Z :=
    (regular_iff hab hZ.1 (fun _ _ => rfl) (fun p _ => (reference_valid hZ p).1)).mpr
      (fun p _ => reference_valid hZ p)
  obtain ⟨n,ε,hε,applyH⟩ := H a b hab Z (cylinder_of_periodic hZ.1 hZ.2.1)
    (equivariant_of_global hZ.2.2.1) hi hr
  refine ⟨n,ε,hε,?_⟩
  intro J l k hl hk hs hp he hL hR hI hJ hD
  have hz : Relative.flat a b (defect J) := by
    apply defect_flat
    rintro u (rfl|rfl) t
    · rw [← defect_zero (fun p => (reference_valid hl p).1)]
      exact defect_congr (hL (u,t) le_rfl)
    · rw [← defect_zero (fun p => (reference_valid hk p).1)]
      exact defect_congr (hR (u,t) le_rfl)
  obtain ⟨V,hv,hve,hzv,hm,_,hrv⟩ := applyH J (defect J)
    (cylinder_of_periodic hs hp) (equivariant_of_global he) hI
    (cylinder_of_periodic (defect_smooth hs) (defect_periodic hp))
    (defect_invariant hs he) hz hJ hD
  exact segment_of_repair ha hab hb hl hk hs hp he hL hR hv hve hzv hm hrv

end Manuscript.Join
