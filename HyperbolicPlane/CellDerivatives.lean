import HyperbolicPlane.CellCover

/-! Ordinary derivatives at the endpoints of the closed frequency intervals. -/
noncomputable section
open Set
open scoped Topology ContDiff
namespace HyperbolicPlane.Profiles

/-- Every cell contains a nonempty open interval and both of its endpoints. -/
theorem cell_closed_interval (cell : Cell) : ∃ a b : ℝ, a < b ∧ ∀ t, belongs cell t ↔ t ∈ Icc a b := by
  cases cell with
  | center => exact ⟨-width,width,by linarith [width_pos],fun _ => abs_le⟩
  | positive n =>
    exact ⟨((n:ℝ)+1)*width, (n+2)*width,by nlinarith [width_pos],fun _ => Iff.rfl⟩
  | negative n =>
    refine ⟨-(((n:ℝ)+2)*width),-(((n:ℝ)+1)*width),by nlinarith [width_pos],fun t => ?_⟩
    change (_ ≤ -t ∧ -t ≤ _) ↔ (_ ≤ t ∧ t ≤ _)
    constructor <;> rintro ⟨hl,hr⟩ <;> constructor <;> linarith

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem partial_contDiff {f : Plane → X} (hf : ContDiff ℝ ∞ f) (i : Fin 2) :
    ContDiff ℝ ∞ (partialD i f) := (hf.fderiv_right (by simp)).clm_apply contDiff_const

/-- Two globally smooth expressions agreeing on a closed cell have the same ordinary
coordinate derivatives even on its boundary. -/
theorem partial_eq_on_cell {f g : Plane → X} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (cell : Cell) (he : ∀ p : Plane, belongs cell p.1 → f p = g p) (i : Fin 2) :
    ∀ p : Plane, belongs cell p.1 → partialD i f p = partialD i g p := by
  obtain ⟨a,b,hab,hcell⟩ := cell_closed_interval cell
  rintro ⟨t,u⟩ ht
  have hopen : EqOn (fun s => partialD i f (s,u)) (fun s => partialD i g (s,u)) (Ioo a b) := by
    intro s hs
    have hn : f =ᶠ[𝓝 (s,u)] g := by
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hs)] with q hq
      exact he q ((hcell _).mpr (Ioo_subset_Icc_self hq))
    exact congrArg (fun D : Plane →L[ℝ] X => D (if i = 0 then (1,0) else (0,1))) hn.fderiv_eq
  have hclosed := hopen.closure
    ((partial_contDiff hf i).continuous.comp (continuous_id.prodMk continuous_const))
    ((partial_contDiff hg i).continuous.comp (continuous_id.prodMk continuous_const))
  rw [closure_Ioo hab.ne] at hclosed
  exact hclosed ((hcell t).mp ht)

private theorem iter_partial_smooth {f : Plane → X} (hf : ContDiff ℝ ∞ f) (i : Fin 2) (r : ℕ) :
    ContDiff ℝ ∞ ((partialD i)^[r] f) := by
  induction r with
  | zero => exact hf
  | succ r ih => rw [Function.iterate_succ_apply']; exact partial_contDiff ih i

private theorem iter_partial_eq {f g : Plane → X} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (cell : Cell) (he : ∀ p : Plane, belongs cell p.1 → f p = g p) (i : Fin 2) (r : ℕ) :
    ∀ p : Plane, belongs cell p.1 → ((partialD i)^[r] f) p = ((partialD i)^[r] g) p := by
  induction r with
  | zero => exact he
  | succ r ih =>
    simp only [Function.iterate_succ_apply']
    exact partial_eq_on_cell (iter_partial_smooth hf i r) (iter_partial_smooth hg i r) cell ih i

/-- The cellwise and global mixed jets agree at every incident description of a join. -/
theorem mixedD_eq_on_cell {f g : Plane → X} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (cell : Cell) (he : ∀ p : Plane, belongs cell p.1 → f p = g p) (j h : ℕ) :
    ∀ p : Plane, belongs cell p.1 → mixedD j h f p = mixedD j h g p :=
  iter_partial_eq (iter_partial_smooth hf 1 h) (iter_partial_smooth hg 1 h) cell
    (iter_partial_eq hf hg cell he 1 h) 0 j

end HyperbolicPlane.Profiles
