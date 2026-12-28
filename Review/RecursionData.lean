import Review.AgreementFinite
import Manuscript.Planar.Inverse

/-! Identification of the signed cells and angular data in §3. The
independent twist bound and the bound used in §5 include both ends of
each strip. The equality of the phases is a germ even at those ends. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Filter Set Topology
open scoped ContDiff Real RealInnerProductSpace Matrix
open HyperbolicPlane.Profiles
open HyperbolicPlane.Profiles.Planar
namespace IndependentInverse.Recursion
variable {c Ω : ℝ} {χ root : ℝ → ℝ} {b L i N : ℕ} {t : ℝ}

open IndependentApproximation (cutoff balanced balanceRoot extendCutoff)
open IndependentInverse (onStrip)

def index : ℕ → IndependentApproximation.Strip
  | 0 => none
  | n+1 => some n

theorem on_index (ht : onStrip b t) : IndependentApproximation.onStrip (index b) t := by
  cases b <;> exact ht

theorem frequency_eq (N b : ℕ) :
    frequency N b = IndependentApproximation.k N (index b) := by
  cases b <;> simp [frequency,IndependentApproximation.k,IndependentApproximation.d,index]

theorem cutoff_of_fixed (h : fixedData c χ root) : cutoff χ :=
  ⟨h.2.2.1.contDiffOn,fun u _ => h.2.2.2.1 u,
    fun u hu => h.2.2.2.2.1 u hu.2,fun u hu => h.2.2.2.2.2.1 u hu.1⟩

theorem balanced_of_fixed (h : fixedData c χ root) : balanced root := by
  intro s hs
  obtain ⟨hp,he⟩ := h.2.2.2.2.2.2.2 s hs
  rw [average,smul_eq_mul,mul_eq_zero] at he
  exact ⟨hp,he.resolve_left (by positivity)⟩

theorem ext_eq (h : fixedData c χ root) : extendCutoff χ = χ := by
  funext u
  rcases le_or_gt u 0 with hu|hu
  · exact ((cutoff_of_fixed h).extendCutoff_left (by linarith : u ≤ 1/4)).trans
      (h.2.2.2.2.1 _ (by linarith)).symm
  rcases le_or_gt 1 u with hu'|hu'
  · exact ((cutoff_of_fixed h).extendCutoff_right (by linarith : 3/4 ≤ u)).trans
      (h.2.2.2.2.2.1 _ (by linarith)).symm
  exact (IndependentApproximation.eqOn_extendCutoff χ ⟨hu.le,hu'.le⟩).symm

def seed (h : fixedData c χ root) := makeSeed (cutoff_of_fixed h)
def cell (b : ℕ) (t : ℝ) := signedCell (index b) t
def geom (h : fixedData c χ root) (Ω : ℝ) (b : ℕ) (t : ℝ) :=
  inCell (Data (seed h) c Ω) (cell b t)
def family (h : fixedData c χ root) (Ω : ℝ) :=
  (constructed (seed h) Ω c normalFrame).F

theorem good (h : fixedData c χ root) (hΩ : 0 < Ω) (b : ℕ) (t : ℝ) :
    let g := geom h Ω b t
    Admissible g.seed g.speed g.c g.E :=
  admissible (seed h) hΩ h.1 h.2.1

theorem angle_eq (h : fixedData c χ root) (Ω : ℝ) (b : ℕ) (p : Plane) :
    phase χ root Ω b p = Planar.phase (geom h Ω b p.1) p := by
  have hs : switching (seed h) (cell b p.1) p.1 = deformation χ b p.1 := by
    cases b with
    | zero => rfl
    | succ n =>
      by_cases hp : 0 ≤ p.1
      · simp only [cell,index,signedCell,if_pos hp,Planar.switching,seed,makeSeed,ext_eq h,
          deformation,abs_of_nonneg hp]
        rfl
      · simp only [cell,index,signedCell,if_neg hp,Planar.switching,seed,makeSeed,ext_eq h,
          deformation,abs_of_nonpos (not_le.mp hp).le]
        rfl
  have hm : deformation χ b p.1 ∈ Icc (0:ℝ) 1 := by
    cases b with
    | zero => exact ⟨le_rfl,zero_le_one⟩
    | succ n => exact h.2.2.2.1 _
  change Ω*p.1 + ψ root (deformation χ b p.1) p.2 =
    Ω*p.1 + IndependentApproximation.ψ balanceRoot (switching (seed h) (cell b p.1) p.1) p.2
  rw [hs,ψ,(balanced_of_fixed h).eqOn_balanceRoot hm]
  rfl

theorem angle_germ (h : fixedData c χ root) (Ω : ℝ) (p : Plane) (ht : onStrip b p.1) :
    phase χ root Ω b =ᶠ[𝓝 p] Planar.phase (geom h Ω b p.1) := by
  filter_upwards [continuousAt_fst.eventually (signedCell_local (on_index ht))] with q hq
  have he : geom h Ω b q.1 = geom h Ω b p.1 := congrArg (inCell (Data (seed h) c Ω)) hq
  exact (angle_eq h Ω b q).trans (congrArg (fun g => Planar.phase g q) he)

theorem cell_cases (d : Cell) (ht : belongs d t) :
    ∃ b, onStrip b t ∧ cell b t = d := by
  cases d with
  | center => exact ⟨0,ht,rfl⟩
  | positive n =>
    have hw := width_pos
    have hp : 0 ≤ t := (show 0 ≤ ((n:ℝ)+1)*width by positivity).trans ht.1
    exact ⟨n+1,(onStrip_ends _ _).mpr (.inl ht),if_pos hp⟩
  | negative n =>
    have hw := width_pos
    have hp : ¬ 0 ≤ t := not_le.mpr (neg_pos.mp
      ((show 0 < ((n:ℝ)+1)*width by positivity).trans_le ht.1))
    exact ⟨n+1,(onStrip_ends _ _).mpr (.inr ht),if_neg hp⟩

theorem twist_iff (h : fixedData c χ root) (hΩ : 0 < Ω) :
    twistBound c χ root Ω ↔ StrongTwist (Data (seed h) c Ω) := by
  have he (b : ℕ) (p : Plane) (ht : onStrip b p.1) :
      (radius c p.1 / Real.cosh p.1) * Dt (phase χ root Ω b) p =
      (Planar.radius (geom h Ω b p.1) p.1 / Real.cosh p.1) *
        dt (Planar.phase (geom h Ω b p.1)) p := by
    rw [Dt,(angle_germ h Ω p ht).fderiv_eq, radius_eq (good h hΩ b p.1)]
    rfl
  constructor
  · intro H d p hp
    obtain ⟨b,hb,rfl⟩ := cell_cases d hp
    exact (he b p hb) ▸ H b p hb
  · intro H b p hp
    rw [he b p hp]
    exact H (cell b p.1) p (signedCell_belongs (on_index hp))

theorem Y_agrees (c t : ℝ) : Y c t = IndependentApproximation.Y c t := by
  ext i
  fin_cases i <;> simp [Y,IndependentApproximation.Y,IndependentApproximation.basis,
    IndependentApproximation.q,IndependentApproximation.a,IndependentApproximation.ρ,
    EuclideanSpace.single_apply]

theorem V_agrees (c Ω : ℝ) (χ root : ℝ → ℝ) (b : ℕ) (t θ : ℝ) :
    V c χ root Ω b (t,θ) = IndependentApproximation.V c Ω χ root (index b) t θ := by
  have he : deformation χ b t = IndependentApproximation.s χ (index b) t := by cases b <;> rfl
  ext i
  fin_cases i <;> simp [V,phase,radius,ψ,wave,he,IndependentApproximation.V,
    IndependentApproximation.ψ,IndependentApproximation.basis,IndependentApproximation.a,
    EuclideanSpace.single_apply]

theorem velocity_agrees (h : fixedData c χ root) (hΩ : 0 < Ω) (ht : onStrip b t) (θ : ℝ) :
    toSpace (velocity (geom h Ω b t) t θ) = V c χ root Ω b (t,θ) :=
  (velocity_eq (cutoff_of_fixed h) (balanced_of_fixed h) h.1 h.2.1 hΩ (on_index ht) θ).trans
    (V_agrees _ _ _ _ _ _ _).symm

end IndependentInverse.Recursion
