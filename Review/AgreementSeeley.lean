import Manuscript.Seeley.Extension
import Review.IndependentRelative

/-! Comparison at each operator, on arbitrary representatives and all endpoint pairs. -/
noncomputable section
open Set IndependentRelative
namespace Manuscript.Seeley

theorem band_agrees (l r : ℝ) : band l r = strip l r := by
  ext p
  exact mem_band

theorem smooth_agrees (l r : ℝ) (f : Field) : Smooth l r f ↔ smoothCylinder l r f := by
  rw [Smooth,band_agrees]
  rfl

theorem double_agrees (l r : ℝ) (f : Field) : Double l r f ↔ smoothDouble l r f := by
  simp only [Double,Angular,smoothDouble,mem_univ,true_implies]
  exact and_congr_right fun _ => and_comm

theorem extension_agrees : Theorem82 ↔ IndependentRelative.extension := by
  simp only [Theorem82,Extends,IndependentRelative.extension,smooth_agrees,double_agrees,
    Bounds,boundedOrder,band_agrees]
  apply forall_congr'
  intro l
  apply forall_congr'
  intro r
  apply imp_congr_right
  intro _
  apply exists_congr
  intro E
  apply and_congr_left
  intro _
  apply forall_congr'
  intro f
  exact imp_congr_right fun _ => and_comm

end Manuscript.Seeley
