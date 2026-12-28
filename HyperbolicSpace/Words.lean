import HyperbolicSpace.Angular

/-! Ordered partial derivatives and product estimates for the iteration in §8. -/

noncomputable section
open scoped ContDiff

namespace HyperbolicSpace.Annulus

abbrev Scalar := Plane → ℝ
def dir (i : Bool) : Plane := if i then (0,1) else (1,0)
def diff (i : Bool) (f : Scalar) (p : Plane) := fderiv ℝ f p (dir i)

def pd : List Bool → Scalar → Scalar
  | [], f => f
  | i::l, f => pd l (diff i f)

variable {f g : Scalar} {a b : ℝ} {i : Bool} {l : List Bool}

@[simp] theorem pd_nil (f : Scalar) : pd [] f = f := rfl
theorem pd_cons (i : Bool) (l : List Bool) (f : Scalar) : pd (i::l) f = pd l (diff i f) := rfl

theorem diff_smooth (hf : ContDiff ℝ ∞ f) (i : Bool) : ContDiff ℝ ∞ (diff i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem pd_smooth (hf : ContDiff ℝ ∞ f) (l : List Bool) : ContDiff ℝ ∞ (pd l f) := by
  induction l generalizing f with
  | nil => exact hf
  | cons i l ih => exact ih (diff_smooth hf i)

theorem pd_append (l m : List Bool) (f : Scalar) : pd (l ++ m) f = pd m (pd l f) := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih => exact ih (diff i f)

theorem diff_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Bool) :
    diff i (f + g) = diff i f + diff i g := by
  funext p
  unfold diff
  rw [fderiv_add (hf.differentiable (by simp) p) (hg.differentiable (by simp) p)]
  rfl

theorem diff_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Bool) :
    diff i (f * g) = diff i f * g + f * diff i g := by
  funext p
  have d := (hf.differentiable (by simp) p).hasFDerivAt.mul
    (hg.differentiable (by simp) p).hasFDerivAt
  simp [diff, d.fderiv, mul_comm, add_comm]

theorem pd_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (l : List Bool) :
    pd l (f+g) = pd l f + pd l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons i l ih =>
    rw [pd_cons, diff_add hf hg, ih (diff_smooth hf i) (diff_smooth hg i)]
    rfl

@[simp] theorem pd_zero (l : List Bool) : pd l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have hz : diff i 0 = 0 := by ext; simp [diff]
    rw [pd_cons, hz, ih]

theorem pd_const (a : ℝ) (hl : l ≠ []) : pd l (fun _ => a) = 0 := by
  cases l with
  | nil => contradiction
  | cons i l =>
    have hz : diff i (fun _ => a) = 0 := by ext; simp [diff]
    rw [pd_cons, hz, pd_zero]

theorem pd_mul_cons (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Bool) (l : List Bool) :
    pd (i::l) (f*g) = pd l (diff i f * g) + pd l (f * diff i g) := by
  rw [pd_cons, diff_mul hf hg]
  exact pd_add ((diff_smooth hf i).mul hg) (hf.mul (diff_smooth hg i)) l

theorem pd_mul_abs (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (l : List Bool)
    (p : Plane) (B : ℝ)
    (h : ∀ u v : List Bool, u.length + v.length = l.length →
      |pd u f p| * |pd v g p| ≤ B) :
    |pd l (f*g) p| ≤ 2^l.length * B := by
  induction l generalizing f g with
  | nil => simpa [abs_mul] using h [] [] rfl
  | cons i l ih =>
    have h₁ := ih (diff_smooth hf i) hg (fun u v huv => h (i::u) v (by simp; omega))
    have h₂ := ih hf (diff_smooth hg i) (fun u v huv => h u (i::v) (by simp; omega))
    rw [pd_mul_cons hf hg, Pi.add_apply, List.length_cons, pow_succ]
    exact (abs_add_le _ _).trans (by linarith)

/-- Separate the pure derivative falling on the first factor. -/
theorem pd_mul_rest (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (l : List Bool)
    (p : Plane) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ u v : List Bool, u.length + v.length = l.length → v ≠ [] →
      |pd u f p| * |pd v g p| ≤ B) :
    |pd l (f*g) p - pd l f p * g p| ≤ 2^l.length * B := by
  induction l generalizing f with
  | nil => simpa
  | cons i l ih =>
    have h₁ := ih (diff_smooth hf i) (fun u v huv => h (i::u) v (by simp; omega))
    have h₂ := pd_mul_abs hf (diff_smooth hg i) l p B
      (fun u v huv => h u (i::v) (by simp; omega) (by simp))
    rw [pd_mul_cons hf hg, Pi.add_apply, pd_cons, List.length_cons, pow_succ, add_sub_right_comm]
    exact (abs_add_le _ _).trans (by linarith)

theorem pd_mul_mixed (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hl : l ≠ [])
    (p : Plane) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ u v : List Bool, u.length + v.length = l.length → u ≠ [] → v ≠ [] →
      |pd u f p| * |pd v g p| ≤ B) :
    |pd l (f*g) p - pd l f p * g p - pd l g p * f p| ≤ 2^l.length * B := by
  cases l with
  | nil => contradiction
  | cons i l =>
    have h₁ := pd_mul_rest (diff_smooth hf i) hg l p hB
      (fun u v huv => h (i::u) v (by simp; omega) (by simp))
    have h₂ := pd_mul_rest (diff_smooth hg i) hf l p hB
      (fun u v huv hv => by rw [mul_comm]; exact h v (i::u) (by simp; omega) hv (by simp))
    rw [pd_mul_cons hf hg, Pi.add_apply, mul_comm f (diff i g), pd_cons, pd_cons,
      List.length_cons, pow_succ, add_sub_right_comm, add_sub_assoc]
    exact (abs_add_le _ _).trans (by linarith)

end HyperbolicSpace.Annulus
