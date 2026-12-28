import Manuscript.Seeley.Charts
import Manuscript.Seeley.Cutoff
import Manuscript.Seeley.Reflection

/-! Seeley extension for the cylinder [0,d] × S¹ via a two-term partition. -/
noncomputable section
open Set
open scoped ContDiff
namespace Manuscript.Seeley

variable {d : ℝ} (hd : 0 < d) {f g : Field}

def leftExtension (f : Field) := periodize hd (reflectExtend (trim d f))

include hd in
theorem left_support (f : Field) (p : Point) (hp : 3*d/4 ≤ |p.1|) :
    reflectExtend (trim d f) p = 0 :=
  reflectExtend_support (by positivity) (trim_zero hd f) p hp

theorem left_eq (f : Field) {p : Point} (hp : p ∈ band 0 d) :
    leftExtension hd f p = trim d f p := by
  obtain ⟨h,h'⟩ := mem_band.mp hp
  have he : |p.1| < 5*d/4 := by rw [abs_of_nonneg h]; linarith
  exact (periodize_inside hd (left_support hd f) p he).trans (reflectExtend_eq _ h)

theorem left_double (hf : Smooth 0 d f) : Double 0 d (leftExtension hd f) := by
  refine ⟨periodize_smooth hd (reflectExtend_contDiff (trim_smooth hd hf)
    (trim_bounded hd hf)) (left_support hd f),?_,?_⟩
  · intro p _
    exact reflectExtend_periodic (trim_angular hd hf)
      (toIcoMod (show 0 < 2*d by positivity) (-d) p.1,p.2)
  · intro p
    rw [sub_zero]
    exact periodize_add hd _ p

theorem left_congr (he : EqOn f g (band 0 d)) : leftExtension hd f = leftExtension hd g := by
  unfold leftExtension
  rw [reflectExtend_congr (trim_congr hd he)]

theorem left_linear (hf : Smooth 0 d f) (hg : Smooth 0 d g) (r : ℝ) :
    leftExtension hd (r • f + g) = r • leftExtension hd f + leftExtension hd g := by
  have he : trim d (r • f + g) = r • trim d f + trim d g := by
    ext p
    simp only [trim,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  unfold leftExtension
  rw [he,reflectExtend_linear (trim_smooth hd hf) (trim_bounded hd hf)
    (trim_smooth hd hg) (trim_bounded hd hg)]
  rfl

theorem left_bound (k : ℕ) :
    ∃ C > (0:ℝ), ∀ f, Smooth 0 d f → ∀ M ≥ (0:ℝ),
      Bounds (band 0 d) k f M → Bounds univ k (leftExtension hd f) (C*M) := by
  obtain ⟨C,hc,hb⟩ := trim_bound hd k
  refine ⟨reflectConst k*C,mul_pos (reflectConst_pos k) hc,?_⟩
  intro f hf M hm h j hj p _
  rw [iteratedFDerivWithin_univ,mul_assoc]
  exact periodize_bound hd (left_support hd f)
    (reflectExtend_bound (trim_smooth hd hf) (trim_bounded hd hf) hj (by positivity)
      (hb f hf M hm h j hj)) p

def patch (f : Field) := leftExtension hd f + rev d (leftExtension hd (rev d f))

theorem patch_eq (f : Field) : EqOn (patch hd f) f (band 0 d) := by
  intro p hp
  change leftExtension hd f p + leftExtension hd (rev d f) (d-p.1,p.2) = f p
  rw [left_eq hd _ hp,left_eq hd _ (rev_maps hp)]
  simp only [trim,rev,sub_sub_cancel,Prod.mk.eta,← add_mul,mask_add hd,one_mul]

theorem Double.add (hf : Double 0 d f) (hg : Double 0 d g) : Double 0 d (f+g) :=
  ⟨hf.1.add hg.1, fun p h => congrArg₂ (·+·) (hf.2.1 p h) (hg.2.1 p h),
    fun p => congrArg₂ (·+·) (hf.2.2 p) (hg.2.2 p)⟩

theorem patch_linear (hf : Smooth 0 d f) (hg : Smooth 0 d g) (r : ℝ) :
    patch hd (r • f + g) = r • patch hd f + patch hd g := by
  have he : rev d (r • f + g) = r • rev d f + rev d g := rfl
  unfold patch
  rw [he,left_linear hd hf hg,left_linear hd hf.rev hg.rev]
  ext p
  simp only [rev, Pi.add_apply,Pi.smul_apply,smul_add]
  abel

theorem Bounds.plus {k : ℕ} {M : ℝ} (hf : Bounds univ k f M) (hg : Bounds univ k g M)
    (h₁ : ContDiff ℝ ∞ f) (h₂ : ContDiff ℝ ∞ g) : Bounds univ k (f+g) (M+M) := by
  intro j hj p hp
  have hu := hf j hj p hp
  have hv := hg j hj p hp
  rw [iteratedFDerivWithin_univ] at hu hv ⊢
  rw [iteratedFDeriv_add_apply (contDiff_infty.mp h₁ j).contDiffAt (contDiff_infty.mp h₂ j).contDiffAt]
  exact (norm_add_le _ _).trans (add_le_add hu hv)

theorem patch_extends : Extends 0 d (patch hd) := by
  refine ⟨fun f hf => ⟨patch_eq hd f,(left_double hd hf).add (left_double hd hf.rev).rev⟩,
    fun f g _ _ he => ?_,fun _ _ hf hg r => patch_linear hd hf hg r,?_⟩
  · have he' : EqOn (rev d f) (rev d g) (band 0 d) := fun _ hp => he (rev_maps hp)
    unfold patch
    rw [left_congr hd he,left_congr hd he']
  · intro k
    obtain ⟨C,hc,h⟩ := left_bound hd k
    refine ⟨C+C,by positivity,?_⟩
    intro f hf M hm hb
    rw [add_mul]
    exact (h f hf M hm hb).plus ((h _ hf.rev M hm (hb.rev hd)).rev_univ d)
      (left_double hd hf).1 (left_double hd hf.rev).rev.1

end Manuscript.Seeley
