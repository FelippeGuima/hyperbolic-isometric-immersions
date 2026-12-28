import Mathlib

/-! # Fourier coefficients on a rectangular torus

Functions on the torus are represented by periodic functions on the plane.
Both integrals are normalized averages. -/

noncomputable section
open Real
open scoped ContDiff

namespace Manuscript.Torus

def Smooth (L : ℝ) (f : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ (∀ p : ℝ × ℝ, f (p.1+L,p.2) = f p) ∧
    ∀ p : ℝ × ℝ, f (p.1,p.2+2*π) = f p

def size (j : ℤ × ℤ) : ℝ := 1 + max |(j.1:ℝ)| |(j.2:ℝ)|

theorem one_le_size (j : ℤ × ℤ) : 1 ≤ size j :=
  le_add_of_nonneg_right (le_max_of_le_left (abs_nonneg _))

theorem size_pos (j : ℤ × ℤ) : 0 < size j := zero_lt_one.trans_le (one_le_size j)

def wave (L : ℝ) (j : ℤ × ℤ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp (((2*π*(j.1:ℝ)*p.1/L + (j.2:ℝ)*p.2 : ℝ) : ℂ) * Complex.I)

def single (T : ℝ) (g : ℝ → ℂ) (i : ℤ) : ℂ :=
  (1 / T) • ∫ t in (0:ℝ)..T, fourier (-i) (t : AddCircle T) * g t

def coeff (L : ℝ) (f : ℝ × ℝ → ℝ) (j : ℤ × ℤ) : ℂ :=
  single (2*π) (fun θ => single L (fun t => (f (t,θ) : ℂ)) j.1) j.2

theorem wave_norm (L : ℝ) (j : ℤ × ℤ) (p : ℝ × ℝ) : ‖wave L j p‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem wave_fourier (L : ℝ) (j : ℤ × ℤ) (p : ℝ × ℝ) :
    wave L j p = fourier j.1 (p.1 : AddCircle L) * fourier j.2 (p.2 : AddCircle (2*π)) := by
  rw [wave, fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
  push_cast
  congr 1
  rw [show 2 * (π:ℂ) * Complex.I * j.2 * p.2 / (2 * (π:ℂ)) =
      (j.2:ℂ) * p.2 * Complex.I by
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_pos.ne']]
  ring

theorem wave_period_fst (L : ℝ) (j : ℤ × ℤ) (p : ℝ × ℝ) :
    wave L j (p.1 + L,p.2) = wave L j p := by
  rw [wave_fourier, wave_fourier, AddCircle.coe_add_period]

theorem wave_period_snd (L : ℝ) (j : ℤ × ℤ) (p : ℝ × ℝ) :
    wave L j (p.1,p.2 + 2*π) = wave L j p := by
  rw [wave_fourier, wave_fourier, AddCircle.coe_add_period]

theorem wave_smooth (L : ℝ) (j : ℤ × ℤ) : ContDiff ℝ ∞ (wave L j) := by
  change ContDiff ℝ ∞ (fun p : ℝ × ℝ => Complex.exp (Complex.ofRealCLM (2*π*(j.1:ℝ)*p.1/L + (j.2:ℝ)*p.2) * Complex.I))
  fun_prop

end Manuscript.Torus
