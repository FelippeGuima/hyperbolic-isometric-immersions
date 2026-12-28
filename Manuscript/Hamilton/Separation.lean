import Manuscript.Hamilton.Data

/-! # Separation by the high seminorms

Tameness of the embedding into the weighted sequence space makes each
sufficiently high grading seminorm separating. -/

noncomputable section
namespace Manuscript.Hamilton

universe u w

theorem fast.eq_zero_of_weight_nonpos {B : Type w} [NormedAddCommGroup B]
    {x : ℕ → B} (hx : fast x) {n : ℕ} (h : weight n x ≤ 0) : x = 0 := by
  funext i
  have hi : Real.exp ((n:ℝ) * i) * ‖x i‖ ≤ 0 :=
    ((hx n).le_tsum i (fun _ _ => by positivity)).trans h
  exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hi (Real.exp_pos _))

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [UniformSpace E] {p : ℕ → Seminorm ℝ E}

theorem tameSpace.separates (hp : tameSpace.{u,w} p) :
    ∃ b : ℕ, ∀ n ≥ b, ∀ x, p n x = 0 → x = 0 := by
  obtain ⟨_,_,_,_,_,_,B,_,_,_,i,r,hi,hri,_,⟨d,b,h⟩,_⟩ := hp
  refine ⟨b+d, ?_⟩
  intro n hn x hx
  obtain ⟨D,_,hD⟩ := h (n-d) (by omega)
  have hw : weight (n-d) (i x) ≤ 0 := by
    simpa only [Nat.sub_add_cancel (by omega : d ≤ n), hx, mul_zero] using hD x
  exact hri.injective ((hi x).eq_zero_of_weight_nonpos hw |>.trans i.map_zero.symm)

end Manuscript.Hamilton
