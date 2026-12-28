import Manuscript.Torus.Data
import Manuscript.Torus.Grade
import Manuscript.Seeley.Cylinder

/-! The Cᵏ grading on smooth periodic real-valued functions. -/
noncomputable section
open Set Real
open scoped ContDiff
namespace Manuscript.Torus

def space (L : ℝ) : Submodule ℝ ((ℝ × ℝ) → ℝ) where
  carrier := {f | Smooth L f}
  zero_mem' := ⟨contDiff_const,fun _ => rfl,fun _ => rfl⟩
  add_mem' := by
    intro f g (hf : Smooth L f) (hg : Smooth L g)
    exact ⟨hf.1.add hg.1,fun p => congrArg₂ (·+·) (hf.2.1 p) (hg.2.1 p),
      fun p => congrArg₂ (·+·) (hf.2.2 p) (hg.2.2 p)⟩
  smul_mem' := by
    intro r f (hf : Smooth L f)
    exact ⟨contDiff_const.smul hf.1,fun p => congrArg (r • ·) (hf.2.1 p),
      fun p => congrArg (r • ·) (hf.2.2 p)⟩

variable {L : ℝ} {f : ℝ × ℝ → ℝ}

theorem Smooth.radialJet (hf : Smooth L f) (j : ℕ) (θ : ℝ) :
    Function.Periodic (fun u => iteratedFDeriv ℝ j f (u,θ)) L := by
  have he : (fun p : ℝ × ℝ => f (p + (L,0))) = f := by
    ext p
    change f (p.1+L,p.2+0) = _
    simpa using hf.2.1 p
  intro t
  have hd := congrArg (fun g => iteratedFDeriv ℝ j g (t,θ)) he
  dsimp only at hd
  rw [iteratedFDeriv_comp_add_right] at hd
  simpa [Prod.mk_add_mk] using hd

theorem Smooth.bounded (hL : 0 < L) (hf : Smooth L f) (k : ℕ) :
    ∃ C : ℝ, Grading.upper univ k f C := by
  have hc : Seeley.Smooth 0 L f := ⟨hf.1.contDiffOn,fun p _ => hf.2.2 p⟩
  obtain ⟨M,hM,h⟩ := hc.bounded hL k
  refine ⟨M,hM,fun j hj p _ => ?_⟩
  obtain ⟨u,hu,he⟩ := (hf.radialJet j p.2).exists_mem_Ico₀ hL p.1
  have hp : (u,p.2) ∈ Seeley.band 0 L := Seeley.mem_band.mpr ⟨hu.1,hu.2.le⟩
  have hb := h j hj (u,p.2) hp
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (Seeley.band_unique hL)
    (contDiff_infty.mp hf.1 j).contDiffAt hp] at hb
  rw [iteratedFDerivWithin_univ]
  exact (le_of_eq (congrArg norm he)).trans hb

theorem grading (hL : 0 < L) : Grading.OnSpace univ (space L) :=
  ⟨uniqueDiffOn_univ,fun f => (show Smooth L f.val from f.property).1.contDiffOn,
   fun k f => Smooth.bounded hL f.property k⟩

theorem grade_bound (hL : 0 < L) (f : space L) (k i : ℕ) (hi : i ≤ k) (p : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ i (f : ℝ × ℝ → ℝ) p‖ ≤ (grading hL).norm k f := by
  simpa only [iteratedFDerivWithin_univ] using ((grading hL).bound k f).2 i hi p trivial

end Manuscript.Torus
