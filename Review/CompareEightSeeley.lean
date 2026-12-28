import Manuscript.Seeley.Cylinder
import Review.ExtraEight

/-! Compare Theorem 8.2 by restricting the given operator to its linear domain
and extending it by arbitrary values on nonsmooth representatives. All estimates
use exactly the original constants. -/

noncomputable section

open Set IndependentEight.Annulus

namespace Manuscript.Seeley

namespace EightComparison

variable {a b : ℝ} {f : Field}

theorem band_eq (a b : ℝ) : band a b = strip a b := by
  ext p
  exact mem_band

theorem smooth_iff : Smooth a b f ↔ f ∈ representatives a b := by
  rw [Smooth, band_eq]
  rfl

theorem double_iff : Double a b f ↔ onDouble a b f := by
  simp only [Double, onDouble, Function.Periodic, Angular, mem_univ, true_implies,
    Prod.mk_add_mk, Prod.forall, add_zero]
  exact and_congr_right fun _ => and_comm

def restrict (E : Field → Field) (h : Extends a b E) :
    representatives a b →ₗ[ℝ] Field where
  toFun f := E f.val
  map_add' f g := by
    simpa using h.2.2.1 _ _ (smooth_iff.mpr f.property) (smooth_iff.mpr g.property) 1
  map_smul' t f := by
    have hz : Smooth a b 0 := smooth_iff.mpr (Submodule.zero_mem _)
    have hzero : E 0 = 0 := by
      have he := h.2.2.1 0 0 hz hz 1
      simpa using he.symm
    simpa [hzero] using h.2.2.1 _ 0 (smooth_iff.mpr f.property) hz t

open Classical in
def totalize (E : representatives a b →ₗ[ℝ] Field) (f : Field) : Field :=
  if h : f ∈ representatives a b then E ⟨f,h⟩ else 0

theorem totalize_apply (E : representatives a b →ₗ[ℝ] Field) (hf : Smooth a b f) :
    totalize E f = E ⟨f,smooth_iff.mp hf⟩ := by
  exact dif_pos (smooth_iff.mp hf)

end EightComparison

open EightComparison

theorem theorem82_agrees : Theorem82 ↔ IndependentEight.Annulus.theorem82 := by
  constructor
  · intro H a b hab
    obtain ⟨E, h⟩ := H a b hab
    refine ⟨EightComparison.restrict E h, ?_, ?_, ?_⟩
    · intro f g he
      exact h.2.1 _ _ (smooth_iff.mpr f.property) (smooth_iff.mpr g.property)
        (by rw [band_eq]; exact he)
    · intro f
      obtain ⟨hr, hd⟩ := h.1 _ (smooth_iff.mpr f.property)
      rw [band_eq] at hr
      exact ⟨double_iff.mp hd, hr⟩
    · intro k
      obtain ⟨C, hC, hb⟩ := h.2.2.2 k
      rw [band_eq] at hb
      exact ⟨C,hC,fun f => hb _ (smooth_iff.mpr f.property)⟩
  · intro H a b hab
    obtain ⟨E, he, hr, hb⟩ := H a b hab
    refine ⟨totalize E, ?_, ?_, ?_, ?_⟩
    · intro f hf
      rw [totalize_apply E hf, band_eq]
      obtain ⟨hd, hres⟩ := hr ⟨f,smooth_iff.mp hf⟩
      exact ⟨hres,double_iff.mpr hd⟩
    · intro f g hf hg hfg
      rw [totalize_apply E hf, totalize_apply E hg]
      rw [band_eq] at hfg
      exact he _ _ hfg
    · intro f g hf hg t
      let F : representatives a b := ⟨f,smooth_iff.mp hf⟩
      let G : representatives a b := ⟨g,smooth_iff.mp hg⟩
      have hs : Smooth a b (t • f + g) := smooth_iff.mpr (t • F + G).property
      rw [totalize_apply E hs, totalize_apply E hf, totalize_apply E hg]
      change E (t • F + G) = t • E F + E G
      rw [map_add, map_smul]
    · intro k
      obtain ⟨C,hC,hk⟩ := hb k
      refine ⟨C,hC,?_⟩
      intro f hf M hM hm
      rw [totalize_apply E hf]
      rw [band_eq] at hm
      exact hk _ M hM hm

end Manuscript.Seeley
