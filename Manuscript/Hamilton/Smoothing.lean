import Manuscript.Hamilton.Truncation

/-! # Smoothing operators for Hamilton's tame spaces

The cutoff acts on the sequence space. Passing through the embedding
and retraction costs the sum of their two fixed losses. -/

noncomputable section
namespace Manuscript.Hamilton

universe u w
variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- For a fixed base b and loss d a single family satisfies both estimates.
The constants depend on the two grades, and not on t or x. -/
def Smoothing (p : ℕ → Seminorm ℝ E) (S : ℝ → E →ₗ[ℝ] E) (d b : ℕ) : Prop :=
  ∀ n ≥ b, ∀ m ≥ b, ∃ C > (0:ℝ), ∀ t ≥ (0:ℝ), ∀ x,
    p n (S t x) ≤ C * Real.exp ((max ((n:ℝ)-m) 0 + d) * t) * p m x ∧
    (n + d ≤ m → p n (x - S t x) ≤ C * Real.exp (((n:ℝ)-m+d)*t) * p m x)

section Retraction

variable {B : Type w} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {i : E →ₗ[ℝ] (ℕ → B)} {r : (ℕ → B) → E}
  (hi : ∀ x, fast (i x)) (hri : Function.LeftInverse r i)
  (hr : ∀ x y, fast x → fast y → ∀ c : ℝ, r (c • x + y) = c • r x + r y)

/-- Truncation followed by retraction. Linearity of the retraction is used
only on rapidly decreasing sequences. -/
def smoothCut (t : ℝ) : E →ₗ[ℝ] E where
  toFun x := r (cut t (i x))
  map_add' x y := by
    simpa only [map_add, one_smul] using
      hr _ _ ((hi x).cut_fast t) ((hi y).cut_fast t) 1
  map_smul' c x := by
    have hz : r 0 = 0 := by simpa using hri 0
    simpa only [map_smul, map_zero, add_zero, hz, RingHom.id_apply] using
      hr _ _ ((hi x).cut_fast t) (hi 0) c

theorem smoothCut_remainder (t : ℝ) (x : E) :
    x - smoothCut hi hri hr t x = r (i x - cut t (i x)) := by
  have h := hr _ _ ((hi x).cut_fast t) (hi x) (-1)
  rw [neg_one_smul, neg_one_smul, hri x, add_comm, add_comm _ x, ← sub_eq_add_neg,
    ← sub_eq_add_neg] at h
  exact h.symm

end Retraction

private theorem exp_transfer {A B c d t u v : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hv : 0 ≤ v) (h₁ : A ≤ c * B) (h₂ : B ≤ Real.exp t * u)
    (h₃ : u ≤ d * v) {s : ℝ} (ht : t ≤ s) :
    A ≤ c * d * Real.exp s * v := by
  calc
    A ≤ c * (Real.exp t * u) := h₁.trans (mul_le_mul_of_nonneg_left h₂ hc.le)
    _ ≤ c * (Real.exp t * (d * v)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃ (Real.exp_pos _).le) hc.le
    _ ≤ c * (Real.exp s * (d * v)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr ht) (mul_nonneg hd.le hv)) hc.le
    _ = c * d * Real.exp s * v := by ring

variable [UniformSpace E] {p : ℕ → Seminorm ℝ E}

theorem tameSpace.smoothing (hp : tameSpace.{u,w} p) :
    ∃ (S : ℝ → E →ₗ[ℝ] E) (d b : ℕ), Smoothing p S d b := by
  obtain ⟨_,_,_,_,_,_,B,hB,hV,_,i,r,hi,hri,hr,⟨di,bi,hi'⟩,⟨dr,br,hr'⟩⟩ := hp
  refine ⟨smoothCut hi hri hr, dr + di, max br (bi + di), ?_⟩
  intro n hn m hm
  obtain ⟨Cr,hCr,hCr'⟩ := hr' n (by omega)
  obtain ⟨Ci,hCi,hCi'⟩ := hi' (m-di) (by omega)
  rw [Nat.sub_add_cancel (by omega : di ≤ m)] at hCi'
  refine ⟨Cr*Ci, mul_pos hCr hCi, ?_⟩
  intro t ht x
  have hn' : ((n+dr:ℕ):ℝ) - (m-di:ℕ) = (n:ℝ)-m+(dr+di:ℕ) := by
    rw [Nat.cast_sub (by omega : di ≤ m)]
    push_cast
    ring
  constructor
  · refine exp_transfer hCr hCi (apply_nonneg _ _)
      (hCr' _ ((hi x).cut_fast t)) ((hi x).weight_cut (n+dr) (m-di) t) (hCi' x) ?_
    rw [hn']
    apply mul_le_mul_of_nonneg_right _ ht
    exact max_le (add_le_add_right (le_max_left ..) _) (by positivity)
  · intro h
    rw [smoothCut_remainder]
    refine exp_transfer hCr hCi (apply_nonneg _ _)
      (hCr' _ ((hi x).sub_cut t)) ((hi x).weight_sub_cut
        (by omega : n+dr ≤ m-di) t) (hCi' x) ?_
    rw [hn']

end Manuscript.Hamilton
