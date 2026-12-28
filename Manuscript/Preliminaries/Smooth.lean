import Manuscript.Preliminaries.NormalSolve

/-!
Regularity of the Gram lift and the unique normal solve on the full-rank
region. All derivative assumptions here are local to the coordinate patch.
-/

noncomputable section
open Set Filter
open scoped Matrix ContDiff Topology RealInnerProductSpace
namespace HyperbolicPlane.Preliminaries

open Gauss (induced normalPart secondForm)
open DifferentialInverse (smooth_partial SmoothAt)
open private DifferentialInverse.smooth_det DifferentialInverse.smooth_inv_entry
  from HyperbolicPlane.DifferentialInverse

variable {F V : Surface} {w : OneForm} {h : Tensor} {p : Plane}

theorem smooth_induced (hF : ContDiffAt ℝ ∞ F p) (i j : Fin 2) :
    SmoothAt (induced F i j) p :=
  (smooth_partial hF i).inner ℝ (smooth_partial hF j)

theorem smooth_raised (hF : ContDiffAt ℝ ∞ F p) (hi : Function.Injective (fderiv ℝ F p))
    (hw : ContDiffAt ℝ ∞ w p) : ContDiffAt ℝ ∞ (fun q => raised F q (w q)) p := by
  have hd : SmoothAt (Gauss.det (induced F)) p :=
    ((smooth_induced hF 0 0).mul (smooth_induced hF 1 1)).sub ((smooth_induced hF 0 1).pow 2)
  have h₀ := contDiffAt_pi.mp hw 0
  have h₁ := contDiffAt_pi.mp hw 1
  exact ((((smooth_induced hF 1 1).mul h₀).sub ((smooth_induced hF 0 1).mul h₁)).div hd
    (gram_det_pos hi).ne').prodMk
      ((((smooth_induced hF 0 0).mul h₁).sub ((smooth_induced hF 0 1).mul h₀)).div hd
        (gram_det_pos hi).ne')

theorem smooth_lift (hF : ContDiffAt ℝ ∞ F p) (hi : Function.Injective (fderiv ℝ F p))
    (hw : ContDiffAt ℝ ∞ w p) : ContDiffAt ℝ ∞ (fun q => lift F q (w q)) p :=
  (hF.fderiv_right (by simp)).clm_apply (smooth_raised hF hi hw)

theorem smooth_paired (hF : ContDiffAt ℝ ∞ F p) (hV : ContDiffAt ℝ ∞ V p) :
    ContDiffAt ℝ ∞ (paired F V) p :=
  contDiffAt_pi.mpr fun i => hV.inner ℝ (smooth_partial hF i)

theorem smooth_normalPart (hF : ContDiffAt ℝ ∞ F p) (hi : Function.Injective (fderiv ℝ F p))
    (hV : ContDiffAt ℝ ∞ V p) :
    ContDiffAt ℝ ∞ (fun q => normalPart F q (V q)) p := by
  have he : (fun q => normalPart F q (V q)) =
      fun q => V q - lift F q (paired F V q) := by
    funext q
    exact eq_sub_iff_add_eq'.mpr (normal_decomposition F q (V q)).symm
  rw [he]
  exact hV.sub (smooth_lift hF hi (smooth_paired hF hV))

theorem smooth_forms (hF : ContDiffAt ℝ ∞ F p) (hi : Function.Injective (fderiv ℝ F p))
    (i : Fin 3) : ContDiffAt ℝ ∞ (fun q => forms F q i) p := by
  have hs (a b : Fin 2) : ContDiffAt ℝ ∞ (fun q => secondForm F q a b) p :=
    smooth_normalPart hF hi (smooth_partial (smooth_partial hF b) a)
  fin_cases i
  · exact hs 0 0
  · exact hs 0 1
  · exact hs 1 1

theorem smooth_symNabla (hF : ContDiffAt ℝ ∞ F p) (hi : Function.Injective (fderiv ℝ F p))
    (hw : ContDiffAt ℝ ∞ w p) : ContDiffAt ℝ ∞ (symNabla F w) p := by
  have hc (i j : Fin 2) : ContDiffAt ℝ ∞ (fun q => christoffel F q i j) p := by
    apply smooth_raised hF hi (w := fun q k => Gauss.lower (induced F) i j k q)
    exact contDiffAt_pi.mpr fun k => (((smooth_partial (smooth_induced hF j k) i).add
      (smooth_partial (smooth_induced hF i k) j)).sub
      (smooth_partial (smooth_induced hF i j) k)).div_const _
  have hw' := contDiffAt_pi.mp hw
  have hn (i j : Fin 2) : SmoothAt (fun q => nabla F w q i j) p :=
    (smooth_partial (hw' j) i).sub
      (((hc i j).fst.mul (hw' 0)).add ((hc i j).snd.mul (hw' 1)))
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact contDiffAt_const.mul (hn 0 0)
  · exact (hn 0 1).add (hn 1 0)
  · exact contDiffAt_const.mul (hn 1 1)

private theorem smooth_system (hF : ContDiffAt ℝ ∞ F p) (hi : Function.Injective (fderiv ℝ F p))
    (i : Fin 5) (j : Fin 4) : SmoothAt (fun q => system F q i j) p := by
  have hs (k : Fin 3) := (smooth_forms hF hi k).const_smul (-2 : ℝ)
  have hrow : ContDiffAt ℝ ∞ (fun q => rowFamily F q i) p := by
    fin_cases i
    · exact smooth_partial hF 0
    · exact smooth_partial hF 1
    · exact hs 0
    · exact hs 1
    · exact hs 2
  exact (contDiffAt_piLp 2).mp hrow j

private theorem smooth_systemGram (hF : ContDiffAt ℝ ∞ F p)
    (hi : Function.Injective (fderiv ℝ F p)) (i j : Fin 4) :
    SmoothAt (fun q => systemGram F q i j) p :=
  ContDiffAt.sum (s := Finset.univ) fun k _ =>
    (smooth_system hF hi k i).mul (smooth_system hF hi k j)

theorem fullRank_eventually (hF : ContDiffAt ℝ ∞ F p)
    (hi : Function.Injective (fderiv ℝ F p)) (hr : FullRank F p) :
    ∀ᶠ q in 𝓝 p, Function.Injective (fderiv ℝ F q) → FullRank F q := by
  have hd : SmoothAt (fun q => (systemGram F q).det) p :=
    DifferentialInverse.smooth_det (smooth_systemGram hF hi)
  filter_upwards [hd.continuousAt.eventually_ne (systemGram_ne hr)] with q hq hqi
  exact (fullRank_iff_systemGram_ne hqi).mpr hq

theorem isOpen_fullRank {U : Set Plane} (ho : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    (hi : ∀ q ∈ U, Function.Injective (fderiv ℝ F q)) :
    IsOpen {q ∈ U | FullRank F q} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro q ⟨hq, hr⟩
  filter_upwards [ho.mem_nhds hq,
    fullRank_eventually (hF.contDiffAt (ho.mem_nhds hq)) (hi q hq) hr] with x hx hrx
  exact ⟨hx, hrx (hi x hx)⟩

theorem smooth_normalSolve (hF : ContDiffAt ℝ ∞ F p)
    (hi : Function.Injective (fderiv ℝ F p)) (hr : FullRank F p)
    (hh : ContDiffAt ℝ ∞ h p) :
    ContDiffAt ℝ ∞ (fun q => normalSolve F q (h q)) p := by
  have ha (i : Fin 5) : SmoothAt (fun q => augmented 0 (h q) i) p := by
    fin_cases i
    · exact contDiffAt_const
    · exact contDiffAt_const
    · exact contDiffAt_pi.mp hh 0
    · exact contDiffAt_pi.mp hh 1
    · exact contDiffAt_pi.mp hh 2
  have hb (j : Fin 4) : SmoothAt (fun q => ((system F q)ᵀ *ᵥ augmented 0 (h q)) j) p :=
    ContDiffAt.sum (s := Finset.univ) fun k _ => (smooth_system hF hi k j).mul (ha k)
  exact (contDiffAt_piLp 2).mpr fun i => ContDiffAt.sum (s := Finset.univ) fun j _ =>
    (DifferentialInverse.smooth_inv_entry (smooth_systemGram hF hi) (systemGram_ne hr) i j).mul (hb j)

end HyperbolicPlane.Preliminaries
