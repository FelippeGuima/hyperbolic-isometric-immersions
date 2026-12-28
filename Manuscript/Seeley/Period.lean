import HyperbolicSpace.Definitions
import Mathlib

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! Periodizing a smooth function supported away from both ends of a period.
The values and every differential are locally those of a translate. -/
noncomputable section
open Filter Set
open scoped Topology ContDiff
namespace Manuscript.Seeley

variable {d : ℝ} (hd : 0 < d)

def periodize (f : Field) (p : Point) : ℝ :=
  f (toIcoMod (show 0 < 2*d by positivity) (-d) p.1,p.2)

theorem periodize_add (f : Field) (p : Point) :
    periodize hd f (p.1+2*d,p.2) = periodize hd f p := by
  simp only [periodize, toIcoMod_add_right]

theorem periodize_sub (f : Field) (p : Point) :
    periodize hd f (p.1-2*d,p.2) = periodize hd f p := by
  simp only [periodize, toIcoMod_sub]

theorem periodize_shift (f : Field) (p : Point) (k : ℤ) :
    periodize hd f (p.1 - k • (2*d),p.2) = periodize hd f p := by
  simp only [periodize,toIcoMod_sub_zsmul]

theorem periodize_inside {f : Field} (hs : ∀ p : Point, 3*d/4 ≤ |p.1| → f p = 0)
    (p : Point) (hp : |p.1| < 5*d/4) : periodize hd f p = f p := by
  have hh : 0 < 2*d := by positivity
  have he (u : ℝ) (hu : -d ≤ u) (hu' : u < d) (v : ℝ) :
      periodize hd f (u,v) = f (u,v) := by
    simp only [periodize,(toIcoMod_eq_self hh).mpr (show u ∈ Ico (-d) (-d+2*d) from
      ⟨hu,by linarith⟩)]
  obtain ⟨hl,hr⟩ := abs_lt.mp hp
  by_cases hn : p.1 < -d
  · have hx : f p = 0 := hs _ (by linarith [neg_le_abs p.1])
    rw [hx,← periodize_add hd f p,he _ (by linarith) (by linarith)]
    exact hs _ (by dsimp; linarith [le_abs_self (p.1+2*d)])
  by_cases hm : p.1 < d
  · exact he _ (le_of_not_gt hn) hm p.2
  have hx : f p = 0 := hs _ (by linarith [le_abs_self p.1])
  rw [hx,← periodize_sub hd f p,he _ (by linarith) (by linarith)]
  exact hs _ (by dsimp; linarith [neg_le_abs (p.1-2*d)])

theorem periodize_germ {f : Field} (hs : ∀ p : Point, 3*d/4 ≤ |p.1| → f p = 0)
    (p : Point) : ∃ v : Point, periodize hd f =ᶠ[𝓝 p] fun q => f (q+v) := by
  have hh : 0 < 2*d := by positivity
  let k := toIcoDiv hh (-d) p.1
  have hx : |p.1-k • (2*d)| < 5*d/4 := by
    unfold k
    rw [self_sub_toIcoDiv_zsmul]
    obtain ⟨hl,hr⟩ := toIcoMod_mem_Ico hh (-d) p.1
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  refine ⟨(-(k • (2*d)),0),?_⟩
  have hc : Continuous (fun q : Point => |q.1-k • (2*d)|) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hx)] with q hq
  rw [← periodize_shift hd f q k,periodize_inside hd hs _ hq]
  congr 1; ext <;> simp [sub_eq_add_neg]

theorem periodize_smooth {f : Field} (hf : ContDiff ℝ ∞ f)
    (hs : ∀ p : Point, 3*d/4 ≤ |p.1| → f p = 0) :
    ContDiff ℝ ∞ (periodize hd f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  obtain ⟨v,hv⟩ := periodize_germ hd hs p
  exact (hf.comp (contDiff_id.add (contDiff_const (c := v)))).contDiffAt.congr_of_eventuallyEq hv

theorem periodize_bound {f : Field} (hs : ∀ p : Point, 3*d/4 ≤ |p.1| → f p = 0)
    {j : ℕ} {C : ℝ} (hb : ∀ p, ‖iteratedFDeriv ℝ j f p‖ ≤ C) (p : Point) :
    ‖iteratedFDeriv ℝ j (periodize hd f) p‖ ≤ C := by
  obtain ⟨v,hv⟩ := periodize_germ hd hs p
  rw [(hv.iteratedFDeriv (𝕜 := ℝ) j).self_of_nhds, iteratedFDeriv_comp_add_right]
  exact hb _

end Manuscript.Seeley
