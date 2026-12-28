import HyperbolicSpace.Definitions
import HyperbolicPlane.CompiledInverse

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! Passage from the three physical-coordinate lower bounds to all the denominators in (5.1). -/
noncomputable section
open scoped ContDiff
namespace HyperbolicPlane.JetAlgebra

/-- The order of the rational operator and the power loss precede L. Only the
multiplicative constant and frequency threshold can change with the truncation. -/
theorem uniformInverse_of_physicalMargins (F : Family) (J : ℕ)
    (hs : ∀ L ≥ 4, ∀ N ≥ 1, ContDiff ℝ ∞ (F L N))
    (hm : PhysicalMargins F J) : HasUniformInverse F := by
  classical
  obtain ⟨j,hj,R,hR,hbound⟩ := exists_compiled_inverse J
  obtain ⟨D,hD,hm⟩ := hm
  choose e he using hbound
  let E := Finset.univ.sup (fun a => Finset.univ.sup (fun k => Finset.univ.sup (fun i => e a k i)))
  have hE (a k i) : e a k i ≤ E := calc
    _ ≤ Finset.univ.sup (e a k) := Finset.le_sup (Finset.mem_univ i)
    _ ≤ Finset.univ.sup (fun z => Finset.univ.sup (e a z)) := Finset.le_sup (f := fun z => Finset.univ.sup (e a z)) (Finset.mem_univ k)
    _ ≤ E := Finset.le_sup (f := fun u => Finset.univ.sup (fun z => Finset.univ.sup (e u z))) (Finset.mem_univ a)
  refine ⟨j,j,hj,R,hR,D*E,mul_nonneg hD (Nat.cast_nonneg E),?_⟩
  intro L hL
  obtain ⟨c,hc,N₀,hgeo⟩ := hm L hL
  let c' := min 1 c
  have hc' : 0 < c' := lt_min zero_lt_one hc
  refine ⟨c'^E, pow_pos hc' _, max 1 N₀, ?_⟩
  intro N hN p a k i
  have hN1 : 1 ≤ N := le_trans (le_max_left ..) hN
  have hW : 1 ≤ weight N p.1 := by
    have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    exact one_le_mul_of_one_le_of_one_le hn (one_le_pow₀ (by linarith [Real.one_le_cosh p.1] : 1 ≤ 2 + Real.cosh p.1))
  let δ := c' * weight N p.1 ^ (-D)
  have hw := Real.rpow_pos_of_pos (zero_lt_one.trans_le hW) (-D)
  have hδ : 0 < δ := mul_pos hc' hw
  have hδ1 : δ ≤ 1 := mul_le_one₀ (min_le_left ..) hw.le
    (Real.rpow_le_one_of_one_le_of_nonpos hW (neg_nonpos.mpr hD))
  have hδc : δ ≤ c * weight N p.1 ^ (-D) := mul_le_mul_of_nonneg_right (min_le_right ..) hw.le
  obtain ⟨hd,hq,hj'⟩ := hgeo N ((le_max_right ..).trans hN) p
  have hh := he a k i (F L N) p δ hδ hδ1 (hs L hL N hN1).contDiffAt
    ⟨hδc.trans hd,hδc.trans hq,hδc.trans hj'⟩
  have hpow := (pow_le_pow_of_le_one hδ.le hδ1 (hE a k i)).trans hh
  simpa only [δ, mul_pow, ← Real.rpow_mul_natCast (zero_le_one.trans hW), neg_mul] using hpow

end HyperbolicPlane.JetAlgebra
