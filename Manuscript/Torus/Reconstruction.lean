import Manuscript.Torus.Decay

/-! # Absolute convergence and Fourier reconstruction on the torus -/

noncomputable section
open Real Set Filter
open scoped ContDiff
namespace Manuscript.Torus

private theorem summable_axis : Summable (fun i : ℤ => 1 / (1 + |(i:ℝ)|)^2) := by
  apply Summable.of_norm_bounded_eventually
    (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 2))
  filter_upwards [eventually_cofinite_ne (0:ℤ)] with i hi
  have hp : 0 < |(i:ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hi)
  rw [Real.norm_of_nonneg (by positivity)]
  apply one_div_le_one_div_of_le (by positivity)
  rw [← sq_abs]
  exact pow_le_pow_left₀ hp.le (le_add_of_nonneg_left zero_le_one) 2

theorem summable_size : Summable (fun j => 1 / (size j)^4) := by
  have h := summable_axis.mul_of_nonneg summable_axis
    (fun _ => by positivity) (fun _ => by positivity)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ h
  intro j
  rw [one_div_mul_one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  rw [show size j ^ 4 = size j ^ 2 * size j ^ 2 by ring]
  exact mul_le_mul
    (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (le_max_left ..)) 2)
    (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (le_max_right ..)) 2)
    (by positivity) (sq_nonneg _)

variable {L : ℝ} {f : ℝ × ℝ → ℝ}

private theorem periodic_jet {c : ℝ × ℝ} (hp : Function.Periodic f c)
    (j : ℕ) : Function.Periodic (iteratedFDeriv ℝ j f) c := by
  intro p
  rw [← iteratedFDeriv_comp_add_right, show (fun x => f (x+c)) = f from funext hp]

private theorem jet_bounded (hf : Smooth L f) (hL : 0 < L) (j : ℕ) :
    ∃ M, ∀ p, ‖iteratedFDeriv ℝ j f p‖ ≤ M := by
  have h₁ : Function.Periodic f (L,0) := by
    rintro ⟨x,θ⟩
    simpa [Prod.mk_add_mk] using hf.2.1 (x,θ)
  have h₂ : Function.Periodic f (0,2*π) := by
    rintro ⟨x,θ⟩
    simpa [Prod.mk_add_mk] using hf.2.2 (x,θ)
  have hC := (isCompact_Icc (a := 0) (b := L)).prod (isCompact_Icc (a := 0) (b := 2*π))
  obtain ⟨M,hM⟩ := hC.exists_bound_of_continuousOn
    (hf.1.continuous_iteratedFDeriv (m := j) (WithTop.coe_le_coe.mpr le_top)).continuousOn
  refine ⟨M,?_⟩
  rintro ⟨x,θ⟩
  obtain ⟨i,hi,_⟩ := existsUnique_sub_zsmul_mem_Ico hL x 0
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico (by positivity : 0 < 2*π) θ 0
  rw [← ((periodic_jet h₁ j).zsmul i).sub_eq, ← ((periodic_jet h₂ j).zsmul k).sub_eq]
  apply hM
  simp only [zero_add] at hi hk
  simpa [Prod.mk_sub_mk, Prod.smul_mk] using
    (show (x-i • L, θ-k • (2*π)) ∈ Icc 0 L ×ˢ Icc 0 (2*π) from
      ⟨Ico_subset_Icc_self hi, Ico_subset_Icc_self hk⟩)

theorem Smooth.bounded_derivatives (hf : Smooth L f) (hL : 0 < L) (k : ℕ) :
    ∃ M ≥ (0:ℝ), ∀ i ≤ k, ∀ p, ‖iteratedFDeriv ℝ i f p‖ ≤ M := by
  induction k with
  | zero =>
    obtain ⟨M,hM⟩ := jet_bounded hf hL 0
    refine ⟨max 0 M,le_max_left ..,?_⟩
    intro i hi p
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact (hM p).trans (le_max_right ..)
  | succ k ih =>
    obtain ⟨M,hM,h⟩ := ih
    obtain ⟨D,hD⟩ := jet_bounded hf hL (k+1)
    refine ⟨max M D,hM.trans (le_max_left ..),?_⟩
    intro i hi p
    rcases hi.eq_or_lt with rfl | hi
    · exact (hD p).trans (le_max_right ..)
    · exact (h i (by omega) p).trans (le_max_left ..)

theorem coeff_summable (hL : 0 < L) (hf : Smooth L f) : Summable (coeff L f) := by
  obtain ⟨C,_,hc⟩ := coeff_decay hL 4
  obtain ⟨M,hM,hm⟩ := hf.bounded_derivatives hL 4
  refine Summable.of_norm_bounded (summable_size.mul_left (C*M)) ?_
  intro j
  rw [mul_one_div]
  exact hc hf hM hm j

theorem reconstruction (hL : 0 < L) (hf : Smooth L f) (p : ℝ × ℝ) :
    HasSum (fun j => coeff L f j * wave L j p) (f p : ℂ) := by
  let U (i : ℤ) (θ : ℝ) := single L (fun x => (f (x,θ) : ℂ)) i
  let F (x : ℝ) := (f (x,p.2) : ℂ)
  have hs := coeff_summable hL hf
  have ht : Summable (fun j => coeff L f j * wave L j p) :=
    Summable.of_norm_bounded hs.norm (fun j => by rw [norm_mul,wave_norm,mul_one])
  have hinner (i : ℤ) : HasSum
      (fun k => coeff L f (i,k) * wave L (i,k) p)
      (U i p.2 * fourier i (p.1 : AddCircle L)) := by
    have hc : Continuous (U i) := single_continuous L i
      (g := fun θ x => (f (x,θ) : ℂ)) (Complex.continuous_ofReal.comp
        (hf.1.continuous.comp continuous_swap))
    have hp : Function.Periodic (U i) (2*π) := by
      intro θ
      have he (x : ℝ) : f (x,θ+2*π) = f (x,θ) := hf.2.2 (x,θ)
      simp only [U,he]
    have h := single_reconstruct (by positivity : 0 < 2*π) hc hp (hs.prod_factor i) p.2
    refine (h.mul_right (fourier i (p.1 : AddCircle L))).congr_fun ?_
    intro k
    rw [wave_fourier, mul_comm (fourier _ _), ← mul_assoc]
    rfl
  have hout := ht.hasSum.prod_fiberwise hinner
  have hF : Summable (single L F) := by
    apply Summable.of_norm
    have hn (i : ℤ) : ‖fourier i (p.1 : AddCircle L)‖ = 1 := Circle.norm_coe _
    simpa only [norm_mul, hn, mul_one, U, F] using hout.summable.norm
  have hc : Continuous F := Complex.continuous_ofReal.comp
    (hf.1.continuous.comp (continuous_id.prodMk continuous_const))
  have hp : Function.Periodic F L := fun x => congrArg Complex.ofReal (hf.2.1 (x,p.2))
  exact ht.hasSum_iff.mpr (hout.unique (single_reconstruct hL hc hp hF p.1))

end Manuscript.Torus
