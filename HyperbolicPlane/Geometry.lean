import HyperbolicSpace.Definitions
import HyperbolicPlane.ReviewedDefinitions

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! The complete plane in the global Fermi chart of §2. -/

noncomputable section

namespace HyperbolicPlane

theorem fermiMetric_pos (p v : Plane) (hv : v ≠ 0) : 0 < fermiMetric p v v := by
  obtain ⟨u, w⟩ := v
  have ha := Real.cosh_pos p.1
  change 0 < u * u + Real.cosh p.1 ^ 2 * w * w
  by_cases h : w = 0
  · subst w
    have hu : u ≠ 0 := fun hu => hv (by simp [hu])
    nlinarith [sq_pos_of_ne_zero hu]
  · nlinarith [mul_pos (sq_pos_of_pos ha) (sq_pos_of_ne_zero h), sq_nonneg u]

theorem injective_derivative_of_fermi (F : Surface) (h : Induces F fermiMetric)
    (p : Plane) : Function.Injective (fderiv ℝ F p) := by
  intro v w hvw
  have hz : fderiv ℝ F p (v - w) = 0 := by rw [map_sub, hvw, sub_self]
  by_contra hne
  have he := h p (v - w) (v - w)
  rw [hz, inner_zero_left] at he
  exact (ne_of_gt (fermiMetric_pos p (v-w) (sub_ne_zero.mpr hne))) he.symm

/-- Coordinates (time, first space, second space) with the Lorentz sign convention of §2. -/
abbrev Minkowski := ℝ × ℝ × ℝ

def lorentz (u v : Minkowski) : ℝ := -u.1*v.1 + u.2.1*v.2.1 + u.2.2*v.2.2

def hyperboloidPoint (p : Plane) : Minkowski :=
  (Real.cosh p.1 * Real.cosh p.2, Real.cosh p.1 * Real.sinh p.2, Real.sinh p.1)

def upperSheet := {u : Minkowski // 0 < u.1 ∧ lorentz u u = -1}

theorem hyperboloidPoint_mem (p : Plane) :
    0 < (hyperboloidPoint p).1 ∧ lorentz (hyperboloidPoint p) (hyperboloidPoint p) = -1 := by
  constructor
  · exact mul_pos (Real.cosh_pos _) (Real.cosh_pos _)
  · unfold hyperboloidPoint lorentz
    dsimp
    linear_combination -(Real.cosh p.1)^2 * Real.cosh_sq_sub_sinh_sq p.2 -
      Real.cosh_sq_sub_sinh_sq p.1

/-- A global coordinate inverse: the third coordinate determines t, then the second determines s. -/
def fermiEquiv : Plane ≃ upperSheet where
  toFun p := ⟨hyperboloidPoint p, hyperboloidPoint_mem p⟩
  invFun u := (Real.arsinh u.val.2.2, Real.arsinh (u.val.2.1 / Real.cosh (Real.arsinh u.val.2.2)))
  left_inv := by
    rintro ⟨t,s⟩
    simp [hyperboloidPoint, Real.arsinh_sinh, ne_of_gt (Real.cosh_pos _)]
  right_inv := by
    rintro ⟨⟨x,y,z⟩,hx,hm⟩
    let t := Real.arsinh z
    let s := Real.arsinh (y / Real.cosh t)
    have ht : Real.sinh t = z := Real.sinh_arsinh z
    have hs : Real.cosh t * Real.sinh s = y := by
      rw [show Real.sinh s = y / Real.cosh t from Real.sinh_arsinh _]
      field_simp
    have he := (hyperboloidPoint_mem (t,s)).2
    change -(Real.cosh t * Real.cosh s) * (Real.cosh t * Real.cosh s) +
      (Real.cosh t * Real.sinh s) * (Real.cosh t * Real.sinh s) + Real.sinh t * Real.sinh t = -1 at he
    rw [hs,ht] at he
    change -x*x + y*y + z*z = -1 at hm
    change 0 < x at hx
    have h₁ : Real.cosh t * Real.cosh s = x := by
      nlinarith [mul_pos (Real.cosh_pos t) (Real.cosh_pos s)]
    apply Subtype.ext
    change (Real.cosh t * Real.cosh s, Real.cosh t * Real.sinh s, Real.sinh t) = (x,y,z)
    rw [h₁, hs, ht]

/-- Eq. (2.1) with shear derivative b, in the (t,x) chart. -/
def shearedMetric (b : ℝ → ℝ) (p v w : Plane) : ℝ :=
  v.1*w.1 + Real.cosh p.1^2 * (v.2 + b p.1*v.1) * (w.2 + b p.1*w.1)

def unshearHomeomorph (β : ℝ → ℝ) (hb : Continuous β) : Plane ≃ₜ Plane where
  toFun := unshear β
  invFun p := (p.1, p.2 + β p.1)
  left_inv p := by simp [unshear]
  right_inv p := by simp [unshear]
  continuous_toFun := continuous_fst.prodMk (continuous_snd.sub (hb.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.add (hb.comp continuous_fst))

theorem unshear_metric (β b : ℝ → ℝ) (p v w : Plane) :
    shearedMetric b (unshear β p) (v.1, v.2 - b p.1*v.1) (w.1, w.2 - b p.1*w.1) =
    fermiMetric p v w := by simp [shearedMetric, unshear, fermiMetric]

end HyperbolicPlane
