import Manuscript.Hamilton.Smoothing

/-! # Interpolation from the smoothing estimates

For m ≤ n and n + d < k the middle seminorm is bounded by a geometric
mean of the two outer ones. The loss d appears in the interpolation
exponents. No individual seminorm is assumed to be a norm. -/

noncomputable section
open Filter Topology
namespace Manuscript.Hamilton

universe u w

private theorem balance {u v z A B a b : ℝ} (hu : 0 ≤ u) (hv : u ≤ v)
    (ha : 0 ≤ a) (hb : 0 < b)
    (h : ∀ t ≥ (0:ℝ), z ≤ A * Real.exp (a*t) * u + B * Real.exp (-b*t) * v) :
    z ≤ (A+B) * u ^ (b/(a+b)) * v ^ (a/(a+b)) := by
  have hab : 0 < a+b := by positivity
  rcases hu.eq_or_lt with hu | hu
  · have hlim : Tendsto (fun t => B * Real.exp (-b*t) * v) atTop (𝓝 0) := by
      have hl := Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hb))
      simpa [Function.comp_def] using (hl.const_mul B).mul_const v
    rw [← hu, Real.zero_rpow (by positivity), mul_zero, zero_mul]
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simpa only [← hu, mul_zero, zero_add] using h t ht
  · have hv' := hu.trans_le hv
    let t := (Real.log v - Real.log u) / (a+b)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr (Real.log_le_log hu hv)) hab.le
    have h₁ : Real.exp (a*t) * u = u ^ (b/(a+b)) * v ^ (a/(a+b)) := by
      rw [Real.rpow_def_of_pos hu, Real.rpow_def_of_pos hv', ← Real.exp_add]
      conv_lhs => rw [← Real.exp_log hu, ← Real.exp_add]
      congr 1
      unfold t
      field_simp
      ring
    have h₂ : Real.exp (-b*t) * v = u ^ (b/(a+b)) * v ^ (a/(a+b)) := by
      rw [Real.rpow_def_of_pos hu, Real.rpow_def_of_pos hv', ← Real.exp_add]
      conv_lhs => rw [← Real.exp_log hv', ← Real.exp_add]
      congr 1
      unfold t
      field_simp
      ring
    refine (h t ht).trans_eq ?_
    rw [mul_assoc, mul_assoc B, h₁, h₂, ← add_mul, mul_assoc]

variable {E : Type u} [AddCommGroup E] [Module ℝ E] {p : ℕ → Seminorm ℝ E}
  {S : ℝ → E →ₗ[ℝ] E} {d b : ℕ}

theorem Smoothing.interpolation (hs : Smoothing p S d b)
    (hmono : ∀ x, Monotone (fun n => p n x))
    {m n k : ℕ} (hm : b ≤ m) (hmn : m ≤ n) (hnk : n+d < k) :
    ∃ C > (0:ℝ), ∀ x, p n x ≤
      C * (p m x) ^ (((k:ℝ)-n-d)/(k-m)) * (p k x) ^ (((n:ℝ)+d-m)/(k-m)) := by
  obtain ⟨A,hA,hsm⟩ := hs n (by omega) m hm
  obtain ⟨B,hB,herr⟩ := hs n (by omega) k (by omega)
  have hl : (m:ℝ) ≤ n := by exact_mod_cast hmn
  have hh : (n:ℝ)+d < k := by exact_mod_cast hnk
  have ha : 0 ≤ (n:ℝ)+d-m := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hb : 0 < (k:ℝ)-n-d := by linarith
  refine ⟨A+B,add_pos hA hB,fun x => ?_⟩
  have he : (n:ℝ)+d-m+(k-n-d) = k-m := by ring
  rw [← he]
  refine balance (apply_nonneg _ _) (hmono x (show m ≤ k by omega)) ha hb ?_
  intro t ht
  have h₁ := (hsm t ht x).1
  have h₂ := (herr t ht x).2 hnk.le
  rw [max_eq_left (sub_nonneg.mpr hl), show (n:ℝ)-m+d = n+d-m by ring] at h₁
  rw [show (n:ℝ)-k+d = -(k-n-d) by ring] at h₂
  exact (le_map_add_map_sub (p n) x (S t x)).trans (add_le_add h₁ h₂)

/-- The interpolation exponents use a fixed loss and base for all triples. -/
theorem tameSpace.interpolation [UniformSpace E] (hp : tameSpace.{u,w} p) :
    ∃ d b : ℕ, ∀ m ≥ b, ∀ n ≥ m, ∀ k > n+d, ∃ C > (0:ℝ), ∀ x,
      p n x ≤ C * (p m x) ^ (((k:ℝ)-n-d)/(k-m)) * (p k x) ^ (((n:ℝ)+d-m)/(k-m)) := by
  obtain ⟨S,d,b,hs⟩ := hp.smoothing
  exact ⟨d,b,fun _ hm _ hmn _ hnk => hs.interpolation hp.2.2.2.2.2.1 hm hmn hnk⟩

end Manuscript.Hamilton
