import Manuscript.Ancillary.Cover
import Manuscript.Cyclic.Assembly
import Manuscript.Join.Convergence

/-! A single positive collar width for all horizontal arguments. Regular
periods suffice after multiplying by three to accommodate the cyclic shift. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff Real
open HyperbolicSpace HyperbolicSpace.Blocks

namespace Manuscript.Cyclic
variable {n : ℕ} {a : ℝ} {G : Point (n+1) → Target (n+1)}

def triplePeriod (a : ℝ) (i : Fin (n+1)) := 3 * periods a i

theorem triple_scale (a : ℝ) (i : Fin (n+1)) :
    Real.exp (-width (n+1)) * triplePeriod a i =
    (if finRotate (n+1) i = 0 then 1 else 3) * periods a (finRotate (n+1) i) := by
  have h := cyclic_radii a i
  rw [initial_radii,radii] at h
  unfold triplePeriod periods
  rw [Real.exp_neg,← show factor (n+1) = Real.exp (width (n+1)) from rfl]
  have hn := (factor_pos (n+1)).ne'
  split_ifs at h ⊢ with e
  · rw [e]
    simp only [radius,pow_one] at h
    rw [show scale (0 : Fin (n+1)) = 1 by simp [scale]]
    field_simp
    linear_combination -3*h
  · field_simp
    linear_combination -h

theorem triple_periodic (hp : Periods (periods a) G) :
    Periods (triplePeriod a) G ∧ Periods (triplePeriod a) (G ∘ D (n+1) (width (n+1))) := by
  constructor
  · intro z p
    convert hp (fun i => 3*z i) p using 3
    ext i
    simp [triplePeriod]
    ring
  · intro z p
    let z' : Fin (n+1) → ℤ := fun i =>
      (if i = 0 then 1 else 3) * z ((finRotate (n+1)).symm i)
    have hs : D (n+1) (width (n+1)) (p.1,p.2 + fun i => z i * triplePeriod a i) =
        ((D (n+1) (width (n+1)) p).1,(D (n+1) (width (n+1)) p).2 +
          fun i => z' i * periods a i) := by
      refine Prod.ext rfl ?_
      funext j
      obtain ⟨i,rfl⟩ := (finRotate (n+1)).surjective j
      simp only [D_snd,Pi.add_apply]
      rw [mul_add,mul_left_comm _ (↑(z i) : ℝ),
        triple_scale]
      simp [z',ite_mul]
      split <;> ring
    simp only [Function.comp_apply,hs]
    exact hp z' _

variable {r : ℕ} {L : ℝ} {F : Point r → Target r}
  {P₀ : Equiv.Perm (Target r)} {T : Fin r → ℝ}

theorem common_collar (hL : 0 < L) (hT : ∀ i, 0 < T i) (hF : Periods T F)
    (hD : Periods T (F ∘ D r L))
    (hm : ∀ p : Point r, p.1 = 0 → ∀ᶠ q in 𝓝 p, F (D r L q) = P₀ (F q)) :
    ∃ η : ℝ, 0 < η ∧ 2*η < L ∧ ∀ p : Point r, |p.1| < η → F (D r L p) = P₀ (F p) := by
  have hK : IsCompact (Icc (0 : Fin r → ℝ) T) := isCompact_Icc
  have hu := Join.uniform_at_compact (x := 0) hK (fun q => F (D r L q) = P₀ (F q))
    (fun x _ => hm (0,x) rfl)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨min ε (L/3),lt_min hε (by positivity),by linarith [min_le_right ε (L/3)],?_⟩
  intro p hp
  have hp' : p.1 ∈ Metric.ball (0:ℝ) ε := by
    simpa [Metric.mem_ball, Real.dist_eq] using (lt_min_iff.mp hp).1
  let z : Fin r → ℤ := fun i => -⌊p.2 i / T i⌋
  let x : Fin r → ℝ := p.2 + fun i => z i * T i
  have hx (i : Fin r) : x i ∈ Icc 0 (T i) := by
    simp only [x,z,Pi.add_apply,Int.cast_neg,neg_mul,← sub_eq_add_neg]
    exact ⟨Int.sub_floor_div_mul_nonneg _ (hT i),(Int.sub_floor_div_mul_lt _ (hT i)).le⟩
  have hc : F (D r L (p.1,x)) = P₀ (F (p.1,x)) :=
    hball hp' x ⟨fun i => (hx i).1,fun i => (hx i).2⟩
  exact (hD z p).symm.trans (hc.trans (congrArg P₀ (hF z p)))

theorem uniform_cyclic_collar (ha : 0 < a) (hp : Periods (periods a) G)
    {P₁ : Equiv.Perm (Target (n+1))}
    (hm : ∀ p : Point (n+1), p.1 = 0 →
      ∀ᶠ q in 𝓝 p, G (D (n+1) (width (n+1)) q) = P₁ (G q)) :
    ∃ η : ℝ, 0 < η ∧ 2*η < width (n+1) ∧ ∀ p : Point (n+1), |p.1| < η →
      G (D (n+1) (width (n+1)) p) = P₁ (G p) :=
  common_collar (width_pos n)
    (fun i => mul_pos (by norm_num : (0:ℝ)<3) (mul_pos Real.two_pi_pos (mul_pos ha (scale_pos i))))
    (triple_periodic hp).1 (triple_periodic hp).2 hm

end Manuscript.Cyclic
