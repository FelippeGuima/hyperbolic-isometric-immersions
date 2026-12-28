import Manuscript.Prescribe.Profiles
import Manuscript.Prescribe.Primitive

/-! Speeds of the prescribed circular ends. The smooth cutoff on the square
root is inactive on every profile pair used to build an immersion. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Manuscript.Prescribe

def root (x : ℝ) :=
  Real.sqrt ((1-Real.smoothTransition (4*x-1)) + Real.smoothTransition (4*x-1)*x)

theorem root_smooth : ContDiff ℝ ∞ root := by
  have hs : ContDiff ℝ ∞ (fun x : ℝ => Real.smoothTransition (4*x-1)) :=
    Real.smoothTransition.contDiff.comp (f := fun x : ℝ => 4*x-1) (by fun_prop)
  apply ((contDiff_const.sub hs).add (hs.mul contDiff_id)).sqrt
  intro x
  change (1-Real.smoothTransition (4*x-1)) + Real.smoothTransition (4*x-1)*x ≠ 0
  rcases le_or_gt (4*x-1) 0 with hx|hx
  · simp [Real.smoothTransition.zero_of_nonpos hx]
  · exact ne_of_gt (add_pos_of_nonneg_of_pos
      (sub_nonneg.mpr <| Real.smoothTransition.le_one _) <|
        mul_pos (Real.smoothTransition.pos_of_pos hx) (by linarith))

theorem root_eq {x : ℝ} (hx : 1/2 ≤ x) : root x = Real.sqrt x := by
  simp [root,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 4*x-1)]

def phase (δ a u : ℝ) :=
  (1-Real.smoothTransition (8*(u-a)^2-2)) * ((u-a)/δ)

theorem phase_smooth (δ a : ℝ) : ContDiff ℝ ∞ (phase δ a) := by
  have hs := (Real.smoothTransition.contDiff (n := ⊤)).comp
    (f := fun u : ℝ => 8*(u-a)^2-2) (by fun_prop)
  exact (contDiff_const.sub hs).mul (g := fun u => (u-a)/δ) (by fun_prop)

theorem phase_inner {a u : ℝ} (δ : ℝ) (hu : |u-a| ≤ 1/2) :
    phase δ a u = (u-a)/δ := by
  have h' : 8*(u-a)^2-2 ≤ 0 := by nlinarith [sq_abs (u-a),abs_nonneg (u-a)]
  simp [phase,Real.smoothTransition.zero_of_nonpos h']

theorem phase_outer {a u : ℝ} (δ : ℝ) (hu : 3/4 ≤ |u-a|) : phase δ a u = 0 := by
  have h' : 1 ≤ 8*(u-a)^2-2 := by nlinarith [sq_abs (u-a)]
  simp [phase,Real.smoothTransition.one_of_one_le h']

abbrev Profile := ℝ → ℝ

def speed (k : ℕ) (ρ w : Profile) (u : ℝ) := root (ρ u ^ 2 - (deriv w u / 3^k)^2)
def horizontal (δ a : ℝ) (k : ℕ) (ρ w : Profile) (u : ℝ) :=
  speed k ρ w u * (-Real.sin (phase δ a u))
def vertical (δ a : ℝ) (k : ℕ) (ρ w : Profile) (u : ℝ) :=
  speed k ρ w u * Real.cos (phase δ a u)

def height (δ a : ℝ) (k : ℕ) (ρ w : Profile) (u : ℝ) :=
  δ + primitive a (horizontal δ a k ρ w) u
def rise (δ a : ℝ) (k : ℕ) (ρ w : Profile) :=
  primitive a (vertical δ a k ρ w)

variable {ρ w : Profile}

theorem goodProfile.pos (hf : goodProfile ρ) (u : ℝ) : 0 < ρ u :=
  lt_trans (by norm_num) (hf.2 u).1

theorem square_lower (hρ : goodProfile ρ) (hw : goodProfile w) (k : ℕ) (u : ℝ) :
    1/2 ≤ ρ u ^ 2 - (deriv w u / 3^k)^2 := by
  have hm : 1 ≤ (3:ℝ)^k := one_le_pow₀ (by norm_num)
  have h : |deriv w u / 3^k| < 1/4 := by
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ)<3^k)]
    exact lt_of_le_of_lt (div_le_self (abs_nonneg _) hm) (hw.2 u).2
  nlinarith [(hρ.2 u).1,sq_abs (deriv w u / 3^k),abs_nonneg (deriv w u / 3^k)]

theorem speed_eq (hρ : goodProfile ρ) (hw : goodProfile w) (k : ℕ) (u : ℝ) :
    speed k ρ w u = Real.sqrt (ρ u ^ 2 - (deriv w u / 3^k)^2) :=
  root_eq (square_lower hρ hw k u)

theorem speed_sq (hρ : goodProfile ρ) (hw : goodProfile w) (k : ℕ) (u : ℝ) :
    speed k ρ w u ^ 2 = ρ u ^ 2 - (deriv w u / 3^k)^2 := by
  rw [speed_eq hρ hw,Real.sq_sqrt (by linarith [square_lower hρ hw k u])]

theorem speed_smooth (hρ : ContDiff ℝ ∞ ρ) (hw : ContDiff ℝ ∞ w) (k : ℕ) :
    ContDiff ℝ ∞ (speed k ρ w) :=
  root_smooth.comp ((hρ.pow 2).sub (((contDiff_infty_iff_deriv.mp hw).2.div_const _).pow 2))

theorem horizontal_smooth (hρ : ContDiff ℝ ∞ ρ) (hw : ContDiff ℝ ∞ w) (δ a : ℝ) (k : ℕ) :
    ContDiff ℝ ∞ (horizontal δ a k ρ w) :=
  (speed_smooth hρ hw k).mul (phase_smooth δ a).sin.neg

theorem vertical_smooth (hρ : ContDiff ℝ ∞ ρ) (hw : ContDiff ℝ ∞ w) (δ a : ℝ) (k : ℕ) :
    ContDiff ℝ ∞ (vertical δ a k ρ w) :=
  (speed_smooth hρ hw k).mul (phase_smooth δ a).cos

theorem height_deriv (hρ : ContDiff ℝ ∞ ρ) (hw : ContDiff ℝ ∞ w) (δ a : ℝ) (k : ℕ) (u : ℝ) :
    HasDerivAt (height δ a k ρ w) (horizontal δ a k ρ w u) u :=
  (primitive_hasDeriv a (horizontal_smooth hρ hw δ a k).continuous u).const_add δ

theorem rise_deriv (hρ : ContDiff ℝ ∞ ρ) (hw : ContDiff ℝ ∞ w) (δ a : ℝ) (k : ℕ) (u : ℝ) :
    HasDerivAt (rise δ a k ρ w) (vertical δ a k ρ w u) u :=
  primitive_hasDeriv a (vertical_smooth hρ hw δ a k).continuous u

variable {ι : Type} {L : Filter ι} {R W : ι → Profile}

theorem speed_limit (hr : JetLimit L R ρ) (hw : JetLimit L W w) (k : ℕ) :
    JetLimit L (fun t => speed k (R t) (W t)) (speed k ρ w) :=
  ((hr.pair hw.derive).post (u := fun q => q.1^2 - (q.2 / 3^k)^2)
    (by fun_prop)).post root_smooth

theorem height_limit (hr : JetLimit L R ρ) (hw : JetLimit L W w) (δ a : ℝ) (k : ℕ) :
    JetLimit L (fun t => height δ a k (R t) (W t)) (height δ a k ρ w) :=
  (JetLimit.const L δ).add (((speed_limit hr hw k).mul
    (JetLimit.fixed L (phase_smooth δ a).sin.neg)).integrate a)

theorem rise_limit (hr : JetLimit L R ρ) (hw : JetLimit L W w) (δ a : ℝ) (k : ℕ) :
    JetLimit L (fun t => rise δ a k (R t) (W t)) (rise δ a k ρ w) :=
  ((speed_limit hr hw k).mul (JetLimit.fixed L (phase_smooth δ a).cos)).integrate a

end Manuscript.Prescribe
