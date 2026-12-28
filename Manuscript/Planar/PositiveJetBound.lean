import Manuscript.Planar.PositionJets
import Manuscript.Planar.DefectBound

/-! The positive-jet assertion of Proposition 3.1 from the two bounds (3.7). -/
noncomputable section
open scoped ContDiff
namespace HyperbolicPlane.Profiles.Planar
open CollarRecursion

theorem constructed_positive_jet_of_profiles (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (L : ℕ)
    (hp : ∀ j h : ℕ, ∃ C > (0:ℝ), ∀ cell i, i ∈ Finset.Icc 1 L → ∀ p : Plane,
      belongs cell p.1 → ‖mixedD j h ((coefficients (inCell g cell) L).U i) p‖ ≤ C*Real.cosh p.1^(3*i-2))
    (hm : ∀ j : ℕ, ∃ C > (0:ℝ), ∀ cell i, i ∈ Finset.Icc 1 L → ∀ t, belongs cell t →
      ‖iteratedDeriv j ((coefficients (inCell g cell) L).m i) t‖ ≤ C*Real.cosh t^(3*i-1))
    (j h : ℕ) (hr : 0 < j+h) :
    ∃ C > (0:ℝ), ∀ N ≥ 1, ∀ p : Plane,
      ‖mixedD j h ((constructed g.seed g.speed g.c g.E).F L N) p‖ ≤ C*(weight N p.1)^(j+h) := by
  let S := Finset.Icc 1 L
  let Γ := slowCurve g.seed g.speed g.c g.E L
  have hslow : ∃ B > (0:ℝ), ∀ N ≥ 1, ∀ t : ℝ,
      ‖if h=0 then iteratedDeriv j (Γ N) t else 0‖ ≤ B := by
    by_cases hh : h=0
    · subst h
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
      simpa only [if_pos rfl] using slowCurve_positive_jets g hg L hm n
    · exact ⟨1,zero_lt_one,fun _ _ _ => by simp [hh]⟩
  obtain ⟨B,hB,hslow⟩ := hslow
  obtain ⟨C,hC,hU⟩ := hp j h
  let v := g.c • e₁
  let D := ∑ i ∈ S, (C*4^i*256^h)
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => by positivity
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.toContinuousLinearMap
  refine ⟨(‖e‖+1)*(B+‖v‖+D),by positivity,?_⟩
  intro N hN p
  obtain ⟨cell,hp⟩ := exists_cell p.1
  let g' := inCell g cell
  let k : ℝ := N * (multiplier cell : ℝ)
  let q : Plane := (p.1,k*p.2)
  let W := (weight N p.1)^(j+h)
  let U := (coefficients g' L).U
  let a := if h=0 then iteratedDeriv j (Γ N) p.1 else 0
  let b := if j=0 ∧ h=1 then v else 0
  let u := fun i => (k⁻¹^i*k^h) • mixedD j h (U i) q
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hW : 1 ≤ W := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hn
    (one_le_pow₀ (show 1 ≤ 2+Real.cosh p.1 by linarith [Real.one_le_cosh p.1])))
  have hk : 0 < k := mul_pos (zero_lt_one.trans_le hn) (by exact_mod_cast multiplier_pos cell)
  have hu (i : ℕ) (hi : i ∈ S) : ‖u i‖ ≤ C*4^i*256^h*W := by
    rw [show ‖u i‖ = (k⁻¹^i*k^h)*‖mixedD j h (U i) q‖ by
      simp [u,norm_smul,Real.norm_eq_abs,abs_of_pos hk]]
    calc
      _ ≤ (k⁻¹^i*k^h)*(C*Real.cosh p.1^(3*i-2)) :=
        mul_le_mul_of_nonneg_left (hU cell i hi q hp) (by positivity)
      _ = C*(k⁻¹^i*k^h*Real.cosh p.1^(3*i-2)) := by ring
      _ ≤ C*(4^i*256^h*W) := mul_le_mul_of_nonneg_left
        (position_frequency_factor (j := j) (h := h) hN (Finset.mem_Icc.mp hi).1 cell hp) hC.le
      _ = _ := by ring
  have hsum : ‖∑ i ∈ S, u i‖ ≤ D*W := by
    rw [show D*W = ∑ i ∈ S, C*4^i*256^h*W from Finset.sum_mul ..]
    exact (norm_sum_le ..).trans (Finset.sum_le_sum hu)
  have hb : ‖b‖ ≤ ‖v‖ := by dsimp [b]; split_ifs <;> simp
  have ha : ‖a‖ ≤ B := hslow N hN p.1
  have htotal : ‖a+b+∑ i ∈ S, u i‖ ≤ (B+‖v‖+D)*W := by
    calc
      _ ≤ ‖a‖ + ‖b‖ + ‖∑ i ∈ S, u i‖ := (norm_add_le ..).trans (add_le_add_right (norm_add_le ..) _)
      _ ≤ (B+‖v‖)+D*W := add_le_add (add_le_add ha hb) hsum
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hW (add_nonneg hB.le (norm_nonneg v))]
  have he := position_jet_on_cell g' hg L N hN j h hr p hp
  change mixedD j h ((constructed g.seed g.speed g.c g.E).F L N) p = e (a+b+∑ i ∈ S, u i) at he
  rw [he]
  exact (e.le_opNorm _).trans (by
    calc
      _ ≤ ‖e‖*((B+‖v‖+D)*W) := mul_le_mul_of_nonneg_left htotal (norm_nonneg _)
      _ ≤ _ := by change _ ≤ (‖e‖+1)*(B+‖v‖+D)*W; nlinarith [mul_nonneg (by positivity : 0 ≤ B+‖v‖+D) (zero_le_one.trans hW)])

/-- At fixed total order a single constant works simultaneously for all mixed derivatives. -/
theorem uniform_positive_jet_order {F : Family} (L : ℕ)
    (hf : ∀ j h : ℕ, 0 < j+h → ∃ C > (0:ℝ), ∀ N ≥ 1, ∀ p : Plane,
      ‖mixedD j h (F L N) p‖ ≤ C*(weight N p.1)^(j+h)) :
    ∀ r : ℕ, 0 < r → ∃ C > (0:ℝ), ∀ N ≥ 1, ∀ j h : ℕ, j+h=r → ∀ p : Plane,
      ‖mixedD j h (F L N) p‖ ≤ C*(weight N p.1)^r := by
  intro r hr
  have h (j : Fin (r+1)) := hf j (r-j) (by have := j.isLt; omega)
  choose C hC hc using h
  refine ⟨∑ j, C j, Finset.sum_pos (fun j _ => hC j) Finset.univ_nonempty,?_⟩
  intro N hN j h hj p
  let m : Fin (r+1) := ⟨j,by omega⟩
  have he : r-(m:ℕ)=h := by dsimp [m]; omega
  have hb := hc m N hN p
  rw [he] at hb
  have hd : C m ≤ ∑ j, C j := Finset.single_le_sum (f := C) (fun i _ => (hC i).le) (Finset.mem_univ m)
  exact hb.trans (by change C m*(weight N p.1)^(j+h) ≤ _; rw [hj]; exact mul_le_mul_of_nonneg_right hd (by unfold weight; positivity))

end HyperbolicPlane.Profiles.Planar
