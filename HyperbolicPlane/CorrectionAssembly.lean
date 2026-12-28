import HyperbolicSpace.Definitions
import HyperbolicPlane.NewtonInduction

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! Composition of the holomorphic approximation and Newton iteration in
Proposition 6.1. The three smallness conditions concern only the initial
Gaussian approximation. In particular its metric need not be exact. -/
noncomputable section
open scoped ContDiff
namespace HyperbolicPlane

theorem correction_of_initialization (initial : CorrectionInitialization) : CorrectionStatement := by
  intro g F hs L₀ hc he a₀ ha₀
  obtain ⟨ρ,hρ,G,hG,hg,c₀,D,hc₀,hD,q,j,hj,R,hR,Cg,hCg,HB⟩ := hc
  obtain ⟨d,P,hd,hP,margin⟩ := R.newton_coefficient_margin c₀ D hc₀ hD
  let a := max d a₀
  obtain ⟨b,hb⟩ := exists_nat_gt ((j:ℝ)+c₀+d+3)
  let E := 2+max (2*(P+b*(q+1:ℝ))) (P+b*(q+j:ℝ)+a)
  have ha : 0 ≤ a := hd.trans (le_max_left ..)
  have hE₁ : 2*(P+(b:ℝ)*(q+1)) < E := by dsimp [E]; linarith [le_max_left (2*(P+(b:ℝ)*(q+1))) (P+b*(q+j:ℝ)+a)]
  have hE₂ : P+(b:ℝ)*(q+j)+a+1 < E := by dsimp [E]; linarith [le_max_right (2*(P+(b:ℝ)*(q+1))) (P+b*(q+j:ℝ)+a)]
  have hE : 0 < E := by
    have hpos : 0 ≤ 2*(P+(b:ℝ)*(q+1)) := by positivity
    have hle := le_max_left (2*(P+(b:ℝ)*(q+1))) (P+b*(q+j:ℝ)+a)
    dsimp [E]; linarith
  obtain ⟨L,hL,start⟩ := initial g F L₀ ρ hρ G hG hg hs c₀ hc₀ Cg hCg (by
    intro l hl
    obtain ⟨CF,hCF,c,_,n,hn,H⟩ := HB l hl
    exact ⟨CF,hCF,n,hn,fun N hN => (H N hN).2⟩) he j b hj d E a hd hE ha hb
  obtain ⟨CF,hCF,c,hc,n,hn,HF⟩ := HB L hL
  obtain ⟨κ,hκ,_,K,hK,stable⟩ := margin CF c hCF hc
  obtain ⟨S,hS,n',hn',init⟩ := start κ hκ
  obtain ⟨C,hC,δ,hδ,solve⟩ := R.newton_correction hR hj b E P K a d κ
    (Nat.cast_nonneg _) hK ha (le_max_left ..) hκ hE₁.le (by linarith only [hE₂])
  obtain ⟨m,hm⟩ := exists_nat_gt (S/δ)
  let n₀ := max n (max n' m)
  refine ⟨L,C*S+S,by positivity,n₀,hn.trans (le_max_left ..),fun N hN => ?_⟩
  have Hn : n ≤ N := (le_max_left ..).trans hN
  have Hn' : n' ≤ N := (le_max_left ..).trans ((le_max_right ..).trans hN)
  have Hm : m ≤ N := (le_max_right ..).trans ((le_max_right ..).trans hN)
  have hN₂ := hn.trans Hn
  have hN₁ : 1 ≤ N := by omega
  have hNr : 1 ≤ (N:ℝ) := by exact_mod_cast hN₁
  have hNpos : (0:ℝ) < N := zero_lt_one.trans_le hNr
  have hε : S/(N:ℝ) ≤ δ := by
    rw [div_le_iff₀ hNpos]
    have h := (div_lt_iff₀ hδ).mp hm
    nlinarith [mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ N by exact_mod_cast Hm) hδ.le]
  obtain ⟨f₀,F₀,hG₀,hf₀,hF₀,ef₀,e₀,j₀,C₀⟩ := init N Hn'
  have hF := HF N Hn
  obtain ⟨f,hfa,hfg,hclose⟩ := solve hN₁ G g f₀ F₀
    (fun z v => (jet j (F L N) (z.1.re,z.2.re) v : ℂ)) (S/N) (by positivity) hε
    hG₀ hf₀ (fun p k => (hg p k).symm) ef₀ e₀ j₀
    (fun k u => stable N hN₁ (F L N) hF.1 hF.2.2 b (newtonWidth k) u)
  refine ⟨f,hfa,hfg,?_⟩
  have hCS : C*(S/(N:ℝ)) ≤ C*S := mul_le_mul_of_nonneg_left (div_le_self hS.le hNr) hC.le
  have bound := newton_correction_add_initial hN₁ (le_max_right d a₀) (C := C*S) (by positivity)
    (fun p => (hfa p).differentiableAt) hF₀ ((hs L N hN₂).differentiable (by simp))
    (fun p => (hclose p).trans (mul_le_mul_of_nonneg_right hCS (Real.rpow_nonneg (by dsimp [weight]; positivity) _)))
    (fun p => (C₀ p).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (show 1 ≤ weight N p.1 from one_le_mul_of_one_le_of_one_le hNr
        (one_le_pow₀ (by linarith [Real.cosh_pos p.1] : 1 ≤ 2+Real.cosh p.1)))
      (neg_le_neg (le_max_right d a₀))) hS.le))
  exact bound

end HyperbolicPlane
