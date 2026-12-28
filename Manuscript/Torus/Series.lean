import Manuscript.Torus.Fourier
import Manuscript.Torus.Blocks

/-! Synthesis on the fast sequence space. Four additional grades suffice
for absolute convergence in every prescribed derivative order. -/
noncomputable section
open Real
open scoped ContDiff
namespace Manuscript.Torus
open Hamilton

def mode (L : ℝ) (x : ℕ → Block) (j : Index) : ℝ × ℝ → ℝ :=
  Complex.reCLM ∘ (x (bin j) j • wave L j)

def synth (L : ℝ) (x : ℕ → Block) (p : ℝ × ℝ) := ∑' j, mode L x j p

theorem mode_apply (L : ℝ) (x : ℕ → Block) (j : Index) (p : ℝ × ℝ) :
    mode L x j p = (x (bin j) j * wave L j p).re := rfl

theorem mode_smooth (L : ℝ) (x : ℕ → Block) (j : Index) : ContDiff ℝ ∞ (mode L x j) :=
  Complex.reCLM.contDiff.comp ((contDiff_const (c := x (bin j) j)).mul (wave_smooth L j))

variable {L : ℝ} {x : ℕ → Block}

theorem mode_bound (hL : 0 < L) (k : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ x : ℕ → Block, fast x → ∀ (j : Index) (p : ℝ × ℝ),
      ‖iteratedFDeriv ℝ k (mode L x j) p‖ ≤
        (C * weight (k+4) x) * (1 / size j ^ 4) := by
  obtain ⟨B,hB,h⟩ := wave_bound hL k
  refine ⟨‖Complex.reCLM‖ * B * exp ((k+4:ℕ):ℝ),by positivity,fun x hx j p => ?_⟩
  have hw := (contDiff_infty.mp (wave_smooth L j) k).contDiffAt (x := p)
  unfold mode
  rw [Complex.reCLM.iteratedFDeriv_comp_left
    (f := x (bin j) j • wave L j) ((contDiffAt_const (c := x (bin j) j)).mul hw) (le_refl (k : WithTop ℕ∞)),iteratedFDeriv_const_smul_apply hw]
  refine (Complex.reCLM.norm_compContinuousMultilinearMap_le _).trans ?_
  rw [norm_smul]
  have hg := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h j p)
    (norm_nonneg (x (bin j) j))) (norm_nonneg Complex.reCLM)
  refine hg.trans ?_
  convert mul_le_mul_of_nonneg_left (fast_decay hx k j) (mul_nonneg (norm_nonneg Complex.reCLM) hB.le)
    using 1 <;> ring

theorem synth_smooth (hL : 0 < L) (hx : fast x) : Smooth L (synth L x) := by
  choose C hc h using mode_bound hL
  refine ⟨?_,?_,?_⟩
  · exact contDiff_tsum (v := fun k j => (C k * weight (k+4) x)*(1/size j ^ 4))
      (mode_smooth L x) (fun k _ => summable_size.mul_left _)
      (fun k j p _ => h k x hx j p)
  · intro p
    exact tsum_congr fun j => by rw [mode_apply,mode_apply,wave_period_fst]
  · intro p
    exact tsum_congr fun j => by rw [mode_apply,mode_apply,wave_period_snd]

theorem mode_summable (hL : 0 < L) (hx : fast x) (p : ℝ × ℝ) :
    Summable (fun j => mode L x j p) := by
  obtain ⟨C,_,h⟩ := mode_bound hL 0
  apply (summable_size.mul_left (C * weight (0+4) x)).of_norm_bounded
  intro j
  simpa only [norm_iteratedFDeriv_zero] using h x hx j p

theorem synth_estimate (hL : 0 < L) (i : ℕ) :
    ∃ B ≥ (0:ℝ), ∀ x : ℕ → Block, fast x → ∀ p : ℝ × ℝ,
      ‖iteratedFDeriv ℝ i (synth L x) p‖ ≤ B * weight (i+4) x := by
  choose C hc h using mode_bound hL
  refine ⟨C i * (∑' j : Index, 1/size j ^ 4),
    mul_nonneg (hc i) (tsum_nonneg fun j => by positivity),fun x hx p => ?_⟩
  unfold synth
  rw [iteratedFDeriv_tsum (v := fun k j => C k * weight (k+4) x * (1/size j ^ 4))
    (mode_smooth L x) (fun k _ => summable_size.mul_left _) (fun k j p _ => h k x hx j p)
    (show (i : ℕ∞) ≤ ⊤ from le_top)]
  have hs := summable_size.mul_left (C i * weight (i+4) x)
  have hh := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => h i x hx j p) hs
  refine (norm_tsum_le_tsum_norm hh).trans ((hh.tsum_le_tsum (fun j => h i x hx j p) hs).trans ?_)
  rw [tsum_mul_left]
  exact le_of_eq (by ring)

end Manuscript.Torus
