import HyperbolicSpace.Definitions
import Manuscript.Cyclic.Alignment
import Manuscript.Cyclic.Complete

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! One active annulus and all remaining circles, with the differing
initial radii and horizontal periods of §11. -/
noncomputable section
open scoped ContDiff Real Topology
open HyperbolicSpace HyperbolicSpace.Blocks HyperbolicSpace.Annulus
namespace Manuscript.Cyclic

open private pick pick_apply assemble pairDot_assemble axialPair angularPair
  orbit orbit_metric orbit_smooth orbit_periodic from HyperbolicSpace.Change
variable {n : ℕ} {F : Surface} {p : Point (n+1)} {a : ℝ}

def piece (a : ℝ) (F : Surface) (p : Point (n+1)) : Space (n+1) :=
  assemble 0 0 (F (pick 0 p)) (fun j => orbit (a * scale j) 0 (pick j p))

theorem piece_smooth (a : ℝ) (hF : ContDiffAt ℝ ∞ F (pick 0 p)) :
    ContDiffAt ℝ ∞ (piece a F) p := by
  have h := hF.comp p (pick (0 : Fin (n+1))).contDiff.contDiffAt
  apply contDiffAt_pi.mpr
  intro j
  cases j with
  | none => exact axialPair.contDiff.contDiffAt.comp p h
  | some j =>
    by_cases hj : j = 0
    · simp only [piece,assemble,if_pos hj]
      exact (angularPair 0).contDiff.contDiffAt.comp p h
    · simp only [piece,assemble,if_neg hj]
      exact ((orbit_smooth _ 0).comp (pick j).contDiff).contDiffAt

private theorem piece_deriv (a : ℝ) (hF : ContDiffAt ℝ ∞ F (pick 0 p)) (x : Point (n+1)) :
    fderiv ℝ (piece a F) p x =
      assemble 0 0 (fderiv ℝ F (pick 0 p) (pick 0 x))
        (fun j => fderiv ℝ (orbit (a * scale j) 0) (pick j p) (pick j x)) := by
  have hd := differentiableAt_pi.mp
    ((piece_smooth a hF).differentiableAt (by simp))
  have h := (hF.differentiableAt (by simp)).hasFDerivAt.comp p (pick (0 : Fin (n+1))).hasFDerivAt
  rw [show fderiv ℝ (piece a F) p = _ from fderiv_pi hd]
  funext j
  simp only [ContinuousLinearMap.pi_apply]
  cases j with
  | none =>
    change fderiv ℝ (axialPair ∘ (F ∘ pick 0)) p x = _
    rw [(axialPair.hasFDerivAt.comp p h).fderiv]
    rfl
  | some j =>
    by_cases hj : j = 0
    · simp only [piece,assemble,if_pos hj]
      change fderiv ℝ (angularPair 0 ∘ (F ∘ pick 0)) p x = _
      rw [((angularPair 0).hasFDerivAt.comp p h).fderiv]
      rfl
    · simp only [piece,assemble,if_neg hj]
      change fderiv ℝ (orbit (a*scale j) 0 ∘ pick j) p x = _
      rw [(((orbit_smooth _ 0).differentiable (by simp) _).hasFDerivAt.comp p
        (pick j).hasFDerivAt).fderiv]
      rfl

theorem passive_sum (a : ℝ) (n : ℕ) :
    passive n * a^2 = ∑ j ∈ Finset.univ.erase (0:Fin (n+1)), (radius (a * scale j) 0)^2 := by
  rw [passive,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  simp [radius,mul_pow,mul_comm]

theorem piece_metric (ha : 0 < a)
    (hF : ContDiffAt ℝ ∞ F (pick 0 p))
    (hmet : ∀ x y, fderiv ℝ F (pick 0 p) x ⬝ᵥ fderiv ℝ F (pick 0 p) y =
       (1 - passive n * a^2 * Real.exp (2*p.1))*x.1*y.1 + Real.exp (2*p.1)*x.2*y.2)
    (x y : Point (n+1)) :
    pairDot (fderiv ℝ (piece a F) p x) (fderiv ℝ (piece a F) p y) = metric p x y := by
  rw [piece_deriv a hF,piece_deriv a hF,pairDot_assemble,hmet,passive_sum]
  simp only [orbit_metric (mul_pos ha (scale_pos _)),pick_apply,metric,Finset.sum_add_distrib]
  rw [← Finset.add_sum_erase _ (fun j => x.2 j * y.2 j) (Finset.mem_univ 0)]
  simp only [← Finset.sum_mul,mul_assoc (Real.exp (2*p.1)) (x.2 _),← Finset.mul_sum]
  ring

theorem piece_periodic (ha : 0 < a)
    (hper : ∀ t, Function.Periodic (fun x => F (t,x)) (2*π*a)) :
    Periods (periods (n := n) a) (blockMap _ ∘ piece a F) := by
  intro z p
  apply congrArg (blockMap _)
  unfold piece
  apply congrArg₂ (assemble 0 0)
  · have h0 : periods a (0 : Fin (n+1)) = 2*π*a := by simp [periods,scale]
    change F (p.1,p.2 0 + (z 0 : ℝ) * periods a (0 : Fin (n+1))) = F (p.1,p.2 0)
    rw [h0]
    exact ((hper p.1).int_mul (z 0)) (p.2 0)
  · funext j
    have hp := orbit_periodic (mul_pos ha (scale_pos j)) 0 p.1
    rw [radius,pow_zero,div_one] at hp
    exact (hp.int_mul (z j)) (p.2 j)

def translation (n : ℕ) (v : Vec) : Space (n+1) := assemble 0 0 v 0

theorem piece_end {m : ℕ} {v : Vec} (he : F (pick 0 p) = endMap (passive n) a m (pick 0 p) + v) :
    piece a F p = boundary a m p + translation n v := by
  unfold piece
  rw [he]
  funext i
  rw [Pi.add_apply]
  cases i with
  | none =>
    simp only [assemble,translation,map_add]
    congr 1
    funext k
    fin_cases k <;> rfl
  | some i =>
    by_cases hi : i = 0
    · subst i
      simp only [assemble,translation,if_true,map_add,boundary]
      congr 1
      funext k
      fin_cases k
      · change (-1:ℝ)^0 * _ = _
        rw [pow_zero,one_mul]
        rfl
      · rfl
    · simp only [assemble,translation,if_neg hi,boundary,Pi.zero_apply,add_zero]
      rfl

end Manuscript.Cyclic
