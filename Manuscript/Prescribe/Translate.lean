import Manuscript.Prescribe.Repair

/-! Move the ambient construction from [-1,T+1] to [0,T+2].
Recover the originally given weights and their one-sided derivatives
all the way to both endpoints. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff Real
open HyperbolicSpace.Annulus
namespace Manuscript.Prescribe

def inward (f : Profile) (u : ℝ) := f (u+1)

theorem goodProfile.inward {f : Profile} (h : goodProfile f) :
    goodProfile (inward f) := by
  refine ⟨h.1.comp (contDiff_id.add contDiff_const), fun u => ?_⟩
  unfold Prescribe.inward
  rw [deriv_comp_add_const]
  exact h.2 _

theorem JetLimit.inward {ι : Type} {L : Filter ι} {f : ι → Profile} (hf : JetLimit L f one) :
    JetLimit L (fun t => inward (f t)) one :=
  hf.comp (JetLimit.fixed L (f₀ := fun u : ℝ => u+1) (by fun_prop))

def outward (F : Surface) (p : Plane) := F (p-(1,0))

theorem outward_apply (F : Surface) (u t : ℝ) : outward F (u,t) = F (u-1,t) := by
  simp [outward]

namespace Base
variable (b : Base) {ρ w ρ₀ w₀ : Profile} {F : Surface}

def length := b.T+2
theorem length_pos : 0 < b.length := by unfold length; linarith [b.pos]

theorem translated_end (hρ : goodProfile ρ) (hw : goodProfile w)
    (eρ : EqOn (fun x => ρ (x-1)) ρ₀ (Icc 0 b.length))
    (ew : EqOn (fun x => w (x-1)) w₀ (Icc 0 b.length))
    {u : ℝ} (hu : u ∈ Icc 0 b.length) (k : ℕ) (a v : ℝ)
    (hs : ∀ x ∈ uIcc v (u-1), 3/4 ≤ |x-a|)
    (hf : ∀ t, F (u-1,t) = collar b.δ a k ρ w (u-1,t)) :
    Annular.warpedEnd b.length ρ₀ w₀ (outward F) k
      ((-1:ℝ)^k * height b.δ a k ρ w v) (fun x => rise b.δ a k ρ w (x-1)) u := by
  have hw₁ : HasDerivAt (fun x => w (x-1)) (deriv w (u-1)) u := by
    simpa [Function.comp_def] using
      (hw.1.differentiable (by simp) (u-1)).hasDerivAt.comp u
        ((hasDerivAt_id' u).sub_const 1)
  have hw' : derivWithin w₀ (Icc 0 b.length) u = deriv w (u-1) :=
    (derivWithin_congr ew.symm (ew hu).symm).trans
      (hw₁.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc b.length_pos u hu))
  have hρ' : ρ (u-1) = ρ₀ u := eρ hu
  have he : w (u-1) = w₀ u := ew hu
  constructor
  · rw [← hρ',hw']
    apply HasDerivAt.hasDerivWithinAt
    simpa [Function.comp_def] using
      (rise_outer hρ hw b.δ a (u-1) k (hs _ right_mem_uIcc)).comp u
        ((hasDerivAt_id' u).sub_const 1)
  · intro θ
    rw [outward_apply,hf]
    simp only [collar,circle,he,height_outer hρ hw b.δ a (u-1) v k hs]

theorem translated (hρ : goodProfile ρ) (hw : goodProfile w)
    (eρ : EqOn (fun x => ρ (x-1)) ρ₀ (Icc 0 b.length))
    (ew : EqOn (fun x => w (x-1)) w₀ (Icc 0 b.length))
    (hf : b.realized ρ w F) :
    Annular.warpedJoin b.length ρ₀ w₀ (outward F) ∧ Annular.equivariantOn b.length (outward F) := by
  obtain ⟨hs,hp,he,hm,hl,hr⟩ := hf
  have hG : ContDiff ℝ ∞ (outward F) := hs.comp (contDiff_id.sub contDiff_const)
  have hu : UniqueDiffOn ℝ (Annular.strip b.length) :=
    (uniqueDiffOn_Icc b.length_pos).prod uniqueDiffOn_univ
  refine ⟨⟨?_,⟨hG.contDiffOn,?_⟩,?_⟩,?_⟩
  · intro u _ t
    rw [outward_apply,outward_apply]
    exact hp _ _
  · intro p h
    have hd : fderivWithin ℝ (outward F) (Annular.strip b.length) p =
        fderiv ℝ F (p-(1,0)) := by
      rw [fderivWithin_eq_fderiv (hu p h) (hG.differentiable (by simp) p)]
      unfold outward
      rw [fderiv_comp_sub]
    unfold Annular.warpedMetric
    rw [hd]
    refine ⟨fun x y => ?_,injective hρ hw (hm _)⟩
    rw [bilinear (hm _)]
    have h₁ : ρ (p.1-1) = ρ₀ p.1 := eρ h.1
    have h₂ : w (p.1-1) = w₀ p.1 := ew h.1
    simp only [Prod.fst_sub,h₁,h₂]
  · refine ⟨1/4,by norm_num,by unfold length; linarith [b.pos],
      (-1:ℝ)^0 * height b.δ 0 0 ρ w (-1),(-1:ℝ)^1 * height b.δ b.T 1 ρ w (b.T+1),
      (fun x => rise b.δ 0 0 ρ w (x-1)),(fun x => rise b.δ b.T 1 ρ w (x-1)),?_,?_⟩
    · intro u hu hlu
      apply b.translated_end hρ hw eρ ew hu 0 0 (-1)
      · intro x hx
        have hx' : x ≤ max (-1) (u-1) := hx.2
        have : x ≤ -3/4 := hx'.trans (max_le (by norm_num) (by linarith))
        linarith [neg_le_abs (x-0)]
      · exact fun t => hl (u-1,t) (by dsimp; linarith)
    · intro u hu hru
      unfold length at hru
      apply b.translated_end hρ hw eρ ew hu 1 b.T (b.T+1)
      · intro x hx
        have hx' : min (b.T+1) (u-1) ≤ x := hx.1
        have : b.T+3/4 ≤ x := le_trans (le_min (by linarith) (by linarith)) hx'
        linarith [le_abs_self (x-b.T)]
      · exact fun t => hr (u-1,t) (by dsimp; linarith)
  · intro u _ t
    rw [outward_apply,outward_apply]
    funext i
    change F (reflect (u-1,t)) i = _
    rw [he]
    fin_cases i <;> simp [reflectionSign,HyperbolicSpace.Ribbon.reflect4]

end Base
end Manuscript.Prescribe
