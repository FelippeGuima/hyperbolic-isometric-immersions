import Manuscript.Planar.DatumLimit

/-! Conversion between pointwise and cellwise normalizations in §5. -/
noncomputable section
open Real
open scoped Matrix
namespace HyperbolicPlane.Profiles.Planar

theorem actual_det (F : Surface) (n : ℕ) (c : Cell) (p : Plane) :
    (observationFrame (actualDatum F n c p)).det =
      cosh (cellMidpoint c) * Matrix.det (normalizedFrame F n c p) := by
  let u : V 4 := ![1,cosh (cellMidpoint c),1,1]
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.transpose (normalizedFrame F n c p)
  have h : observationFrame (actualDatum F n c p) = Matrix.of (fun i j => u j * M i j) := by
    ext i j
    fin_cases j <;> simp [observationFrame,actualDatum,u,M,normalizedFrame]
  rw [h,Matrix.det_mul_row]
  simp [u,Fin.prod_univ_four,M]

theorem model_det (g : Geometry) {a : ℝ} (ha : 0 < a) (p : Plane) :
    (observationFrame (modelDatum g a p)).det =
      (cosh p.1 / a) * (referenceRows g p).det := by
  let u : V 4 := ![1,a / cosh p.1, cosh p.1 / a,cosh p.1 / a]
  let M := (referenceRows g p).transpose
  have h : observationFrame (modelDatum g a p) = Matrix.of (fun i j => u j * M i j) := by
    ext i j
    fin_cases j <;> simp [observationFrame,modelDatum,u,M,referenceRows] <;>
      field_simp [(cosh_pos p.1).ne']
  rw [h,Matrix.det_mul_row]
  simp only [M,Matrix.det_transpose]
  congr 1
  simp [u,Fin.prod_univ_four]
  field_simp [(cosh_pos p.1).ne']

end HyperbolicPlane.Profiles.Planar
