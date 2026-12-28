import Manuscript.Relative.ParallelJets
import Manuscript.Relative.LocalInverse

/-! # The derivative orders in §8.3

The output jet at any point of a regular parallel only uses the input jets
on that same parallel. The order losses are four for the immersion and one
for the prescribed symmetric tensor. -/

noncomputable section
open Set HyperbolicSpace.Annulus
open scoped ContDiff Matrix
namespace Manuscript.Relative

open private Good radialMap radial_eq localize radial_smooth radial_solve
  from Manuscript.Relative.LocalInverse

variable {u : ℝ} {n : ℕ} {J K : Surface} {h k : HyperbolicSpace.Annulus.Tensor}

namespace ParallelJets

private theorem sum {ι : Type} {f g : ι → Plane → ℝ} (s : Finset ι)
    (hs : ∀ i, ParallelJets u n (f i) (g i)) :
    ParallelJets u n (fun x => ∑ i ∈ s, f i x) (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact constant _
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hs i).add ih

private theorem prod {ι : Type} {f g : ι → Plane → ℝ} (s : Finset ι)
    (hs : ∀ i, ParallelJets u n (f i) (g i)) :
    ParallelJets u n (fun x => ∏ i ∈ s, f i x) (fun x => ∏ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact constant _
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hs i).mul ih

private theorem det {A B : Plane → Matrix (Fin 4) (Fin 4) ℝ}
    (hab : ∀ i j, ParallelJets u n (fun x => A x i j) (fun x => B x i j)) :
    ParallelJets u n (fun x => (A x).det) (fun x => (B x).det) := by
  simp only [Matrix.det_apply']
  exact sum _ fun σ => (constant _).mul (prod _ fun i => hab (σ i) i)

private theorem inv {A B : Plane → Matrix (Fin 4) (Fin 4) ℝ}
    (hab : ∀ i j, ParallelJets u n (fun x => A x i j) (fun x => B x i j))
    (hd : ∀ θ, (A (u,θ)).det ≠ 0) (i j : Fin 4) :
    ParallelJets u n (fun x => (A x)⁻¹ i j) (fun x => (B x)⁻¹ i j) := by
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,Matrix.adjugate_apply]
  apply ((det hab).comp (fun y => y⁻¹) (fun θ => contDiffAt_id.inv (hd θ))).mul
  apply det
  intro r s
  by_cases hr : r = j
  · subst r
    simp only [Matrix.updateRow_self]
    exact constant _
  · simp only [Matrix.updateRow_ne hr]
    exact hab r s

private theorem inv_frame (hJK : ParallelJets u (n+2) J K)
    (hd : ∀ θ, (frame J (u,θ)).det ≠ 0) (i j : Fin 4) :
    ParallelJets u n (fun x => (frame J x)⁻¹ i j) (fun x => (frame K x)⁻¹ i j) := by
  apply inv _ hd
  intro r s
  fin_cases r
  · exact (hJK.radial.eval s).mono (Nat.le_succ _)
  · exact (hJK.angular.eval s).mono (Nat.le_succ _)
  · exact hJK.radial.radial.eval s
  · exact hJK.angular.angular.eval s

private theorem coeff (hJK : ParallelJets u (n+2) J K) (hg : Good J u) (i : Fin 4) :
    ParallelJets u n (coefficient J i) (coefficient K i) := by
  unfold coefficient Matrix.vecMul dotProduct
  exact sum _ fun j => (hJK.angular.radial.eval j).mul
    (inv_frame hJK (fun θ => (hg θ).1) j i)

private theorem weight (hJK : ParallelJets u (n+2) J K) (hg : Good J u) :
    ParallelJets u n (scalarWeight J) (scalarWeight K) :=
  (constant 2).mul (coeff hJK hg 2)

private theorem denom (hJK : ParallelJets u (n+2) J K) (hg : Good J u) :
    ParallelJets u n (denominator J) (denominator K) :=
  (constant 1).sub (((constant 4).mul (coeff hJK hg 2)).mul (coeff hJK hg 3))

private theorem q (hJK : ParallelJets u (n+3) J K) (hg : Good J u) :
    ParallelJets u n (scalarQ J) (scalarQ K) := by
  have h₀ := hJK.mono (Nat.le_succ (n+2))
  have hc := coeff h₀ hg
  have hw := weight hJK hg
  exact (hw.radial.sub ((constant 2).mul
    (((hc 0).add ((hc 1).mul (weight h₀ hg))).add ((hc 3).mul hw.angular)))).div
      (denom h₀ hg) (fun θ => (hg θ).2)

private theorem forcing (hJK : ParallelJets u (n+2) J K) (hg : Good J u)
    (hhk : ∀ i, ParallelJets u n (h i) (k i)) :
    ParallelJets u n (scalarF J h) (scalarF K k) :=
  (((hhk 1).sub ((coeff hJK hg 2).mul (hhk 0))).sub
    ((coeff hJK hg 3).mul (hhk 2))).div (denom hJK hg) (fun θ => (hg θ).2)

private theorem solution (hJ : ContDiff ℝ ∞ J) (hK : ContDiff ℝ ∞ K)
    (hp : IsPeriodic J) (hp' : IsPeriodic K) (hg : Good J u) (hg' : Good K u)
    (hh : ∀ i, ContDiff ℝ ∞ (h i)) (hk : ∀ i, ContDiff ℝ ∞ (k i))
    (hJK : ParallelJets u (n+3) J K) (hhk : ∀ i, ParallelJets u n (h i) (k i)) :
    ParallelJets u n (scalarV J h) (scalarV K k) := by
  obtain ⟨σ,hs,he,hs'⟩ := localize hJ hp hg
  obtain ⟨τ,ht,he',ht'⟩ := localize hK hp' hg'
  obtain ⟨hq,hf⟩ := radial_smooth hJ hh hs hs'
  obtain ⟨hq',hf'⟩ := radial_smooth hK hk ht ht'
  have h₁ := (q hJK hg).congr (f' := scalarQ J ∘ radialMap σ)
    (g' := scalarQ K ∘ radialMap τ) (fun θ => radial_eq (p := (u,θ)) he _)
    (fun θ => radial_eq (p := (u,θ)) he' _)
  have h₂ := (forcing (hJK.mono (Nat.le_succ (n+2))) hg hhk).congr
    (f' := scalarF J h ∘ radialMap σ) (g' := scalarF K k ∘ radialMap τ)
    (fun θ => radial_eq (p := (u,θ)) he _) (fun θ => radial_eq (p := (u,θ)) he' _)
  have hv := h₁.solve h₂ hq hq' hf hf'
  rw [← radial_solve,← radial_solve] at hv
  exact hv.congr (fun θ => (radial_eq (p := (u,θ)) he _).symm)
    (fun θ => (radial_eq (p := (u,θ)) he' _).symm)

private theorem data (hJK : ParallelJets u (n+4) J K) (hg : Good J u)
    (hhk : ∀ i, ParallelJets u (n+1) (h i) (k i))
    (hv : ParallelJets u (n+1) (scalarV J h) (scalarV K k)) (i : Fin 4) :
    ParallelJets u n (fun x => frameData J h x i) (fun x => frameData K k x i) := by
  have hw := (weight (hJK.mono (Nat.le_succ (n+3))) hg).mul hv
  have ht (j : Fin 3) := ((hhk j).mono (Nat.le_succ n)).div (constant 2) (fun _ => by norm_num)
  fin_cases i
  · exact hv.mono (Nat.le_succ n)
  · exact hw.mono (Nat.le_succ n)
  · exact hv.radial.sub (ht 0)
  · exact hw.angular.sub (ht 2)

private theorem inverse (hJ : ContDiff ℝ ∞ J) (hK : ContDiff ℝ ∞ K)
    (hp : IsPeriodic J) (hp' : IsPeriodic K) (hg : Good J u) (hg' : Good K u)
    (hh : ∀ i, ContDiff ℝ ∞ (h i)) (hk : ∀ i, ContDiff ℝ ∞ (k i))
    (hJK : ParallelJets u (n+4) J K) (hhk : ∀ i, ParallelJets u (n+1) (h i) (k i)) :
    ParallelJets u n (linearInverse J h) (linearInverse K k) := by
  have hv := solution hJ hK hp hp' hg hg' hh hk hJK hhk
  have hm := inv_frame (hJK.mono (show n+2 ≤ n+4 by omega)) (fun θ => (hg θ).1)
  apply pi
  intro i
  unfold linearInverse Matrix.mulVec dotProduct
  exact sum _ fun j => (hm i j).mul (data hJK hg hhk hv j)

end ParallelJets

/-- Equal jets through orders n+4 and n+1 on one parallel give equal n-jets
of the inverse there. No agreement away from that parallel is assumed. -/
theorem linearInverse_jets (hJ : ContDiff ℝ ∞ J) (hK : ContDiff ℝ ∞ K)
    (hp : IsPeriodic J) (hp' : IsPeriodic K)
    (hg : ∀ θ, (frame J (u,θ)).det ≠ 0 ∧ denominator J (u,θ) ≠ 0)
    (hg' : ∀ θ, (frame K (u,θ)).det ≠ 0 ∧ denominator K (u,θ) ≠ 0)
    (hh : ∀ i, ContDiff ℝ ∞ (h i)) (hk : ∀ i, ContDiff ℝ ∞ (k i))
    (n : ℕ)
    (hJK : ∀ i ≤ n+4, ∀ θ, iteratedFDeriv ℝ i J (u,θ) = iteratedFDeriv ℝ i K (u,θ))
    (hhk : ∀ j, ∀ i ≤ n+1, ∀ θ,
      iteratedFDeriv ℝ i (h j) (u,θ) = iteratedFDeriv ℝ i (k j) (u,θ)) :
    ∀ i ≤ n, ∀ θ, iteratedFDeriv ℝ i (linearInverse J h) (u,θ) =
      iteratedFDeriv ℝ i (linearInverse K k) (u,θ) :=
  (ParallelJets.inverse hJ hK hp hp' hg hg' hh hk (n := n)
    ⟨fun _ => hJ.contDiffAt,fun _ => hK.contDiffAt,hJK⟩
    (fun j => ⟨fun _ => (hh j).contDiffAt,fun _ => (hk j).contDiffAt,hhk j⟩)).eq

end Manuscript.Relative
