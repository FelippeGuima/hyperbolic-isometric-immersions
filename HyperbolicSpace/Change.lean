import HyperbolicSpace.Transition

/-!
# Changing the winding of one coordinate

Section 11 uses four coordinates for a single transition and fixed
mutually orthogonal planes for the remaining circles. Here every level
records the number of changes made in one coordinate. All periods divide
the original period, and the reflection on the active plane keeps track
of the orientation at each end.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology Matrix

namespace HyperbolicSpace.Blocks
open HyperbolicSpace.Annulus

variable {r : ℕ} {a b c : ℝ} {i : Fin r} {k : Levels r}

private theorem radius_pos (ha : 0 < a) (m : ℕ) : 0 < radius a m := by
  unfold radius
  positivity

private theorem orientation_sq (m : ℕ) : ((-1:ℝ)^m)^2 = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

/-- A circle in a passive plane. -/
private def orbit (a : ℝ) (m : ℕ) (p : Plane) : Pair := circle a m p.1 p.2

private theorem orbit_smooth (a : ℝ) (m : ℕ) : ContDiff ℝ ∞ (orbit a m) := by
  apply contDiff_pi.mpr
  intro j
  fin_cases j <;> simp [orbit, circle, div_eq_mul_inv] <;> fun_prop

private theorem orbit_deriv (ha : 0 < a) (m : ℕ) (p x : Plane) :
    fderiv ℝ (orbit a m) p x =
      let d := radius a m
      let θ := p.2 / d
      ![(-1:ℝ)^m * Real.exp p.1 * (d*x.1*Real.cos θ - x.2*Real.sin θ),
        Real.exp p.1 * (d*x.1*Real.sin θ + x.2*Real.cos θ)] := by
  let d := radius a m
  let s := (-1:ℝ)^m
  let l := fun t : ℝ => (p.1 + t*x.1,p.2 + t*x.2)
  have ht : HasDerivAt (fun t : ℝ => p.1 + t*x.1) x.1 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const x.1).const_add p.1
  have hu : HasDerivAt (fun t : ℝ => p.2 + t*x.2) x.2 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const x.2).const_add p.2
  have hl : HasDerivAt l x 0 := ht.prodMk hu
  have h0 : l 0 = p := by simp [l]
  have hd := ((orbit_smooth a m).differentiable (by simp) (l 0)).hasFDerivAt.comp_hasDerivAt 0 hl
  rw [h0] at hd
  apply hd.unique
  have hθ := hu.div_const d
  have hdn : d ≠ 0 := (radius_pos ha m).ne'
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j
  · change HasDerivAt
      (fun t => s*d*Real.exp (p.1+t*x.1)*Real.cos ((p.2+t*x.2)/d))
      (s*Real.exp p.1*(d*x.1*Real.cos (p.2/d) - x.2*Real.sin (p.2/d))) 0
    convert (ht.exp.const_mul (s*d)).mul hθ.cos using 1
    simp only [zero_mul, add_zero]
    field_simp
    ring
  · change HasDerivAt
      (fun t => d*Real.exp (p.1+t*x.1)*Real.sin ((p.2+t*x.2)/d))
      (Real.exp p.1*(d*x.1*Real.sin (p.2/d) + x.2*Real.cos (p.2/d))) 0
    convert (ht.exp.const_mul d).mul hθ.sin using 1
    simp only [zero_mul, add_zero]
    field_simp

private theorem orbit_metric (ha : 0 < a) (m : ℕ) (p x y : Plane) :
    fderiv ℝ (orbit a m) p x ⬝ᵥ fderiv ℝ (orbit a m) p y =
      (radius a m)^2 * Real.exp (2*p.1) * x.1 * y.1 + Real.exp (2*p.1) * x.2 * y.2 := by
  rw [orbit_deriv ha, orbit_deriv ha, two_mul, Real.exp_add]
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  generalize hs : (-1:ℝ)^m = s
  have hsq : s^2 = 1 := hs ▸ orientation_sq m
  generalize hθ : p.2 / radius a m = θ
  have htr := Real.sin_sq_add_cos_sq θ
  generalize Real.exp p.1 = E
  generalize radius a m = d
  linear_combination E^2 * ((d*x.1*Real.cos θ-x.2*Real.sin θ) *
    (d*y.1*Real.cos θ-y.2*Real.sin θ)) * hsq +
    E^2 * (d^2*x.1*y.1+x.2*y.2) * htr

private theorem orbit_periodic (ha : 0 < a) (m : ℕ) (t : ℝ) :
    Function.Periodic (fun x => circle a m t x) (2*Real.pi*radius a m) := by
  intro x
  have hd := (radius_pos ha m).ne'
  simp only [circle, add_div, mul_div_cancel_right₀ _ hd, Real.cos_add_two_pi, Real.sin_add_two_pi]

private theorem common_period {E : Type} {F : ℝ → E} {m : ℕ}
    (h : Function.Periodic F (2*Real.pi*radius a m)) (z : ℤ) (x : ℝ) :
    F (x + z * (2*Real.pi*a)) = F x := by
  have he : ((3^m:ℕ) : ℝ) * (2*Real.pi*radius a m) = 2*Real.pi*a := by
    unfold radius
    push_cast
    field_simp
  rw [← he]
  exact ((h.nat_mul (3^m)).int_mul z) x

/-! Accounting for the radial speeds. -/

private def passive (k : Levels r) (i : Fin r) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, ((3:ℝ)^(k i) / 3^(k j))^2

private theorem passive_nonneg (k : Levels r) (i : Fin r) : 0 ≤ passive k i :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem passive_sum (k : Levels r) (i : Fin r) (a : ℝ) :
    passive k i * (radius a (k i))^2 =
      ∑ j ∈ Finset.univ.erase i, (radius a (k j))^2 := by
  rw [passive, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  unfold radius
  rw [← mul_pow]
  congr 1
  field_simp

private theorem radius_add (a : ℝ) (n m : ℕ) :
    radius (radius a n) m = radius a (n+m) := by
  simp only [radius, pow_add]
  field_simp

private def relevel (k : Levels r) (i : Fin r) (m : ℕ) : Levels r :=
  Function.update k i (k i + m)

private theorem relevel_zero (k : Levels r) (i : Fin r) : relevel k i 0 = k := by
  simp [relevel]

private theorem radialSum_relevel (k : Levels r) (i : Fin r) (m : ℕ) (a : ℝ) :
    radialSum a (relevel k i m) =
      passive k i * (radius a (k i))^2 + (radius (radius a (k i)) m)^2 := by
  rw [radialSum, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), passive_sum, radius_add]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [relevel, Function.update_of_ne (Finset.mem_erase.mp hj).1]
  · rw [relevel, Function.update_self]

/-! The active four coordinates and the orthogonal sum. -/

private def pick (i : Fin r) : Point r →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℝ (Fin r → ℝ)).prod
    ((ContinuousLinearMap.proj i : (Fin r → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (Fin r → ℝ)))

private theorem pick_apply (i : Fin r) (x : Point r) : pick i x = (x.1, x.2 i) := rfl

private def coord (i : Fin 4) : Vec →L[ℝ] ℝ := ContinuousLinearMap.proj i

private def angularPair (m : ℕ) : Vec →L[ℝ] Pair :=
  ContinuousLinearMap.pi ![((-1:ℝ)^m) • coord 0, coord 1]

private def axialPair : Vec →L[ℝ] Pair :=
  ContinuousLinearMap.pi ![coord 2, coord 3]

private theorem active_dot (m : ℕ) (x y : Vec) :
    axialPair x ⬝ᵥ axialPair y + angularPair m x ⬝ᵥ angularPair m y = x ⬝ᵥ y := by
  simp only [dotProduct, Fin.sum_univ_two, Fin.sum_univ_four]
  change x 2 * y 2 + x 3 * y 3 + ((-1:ℝ)^m * x 0 * ((-1:ℝ)^m * y 0) + x 1 * y 1) =
    x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3
  linear_combination (x 0 * y 0) * orientation_sq m

private def assemble (k : Levels r) (i : Fin r) (v : Vec) (P : Fin r → Pair) : Space r
  | none => axialPair v
  | some j => if j = i then angularPair (k i) v else P j

private theorem pairDot_assemble (k : Levels r) (i : Fin r) (v w : Vec)
    (P Q : Fin r → Pair) :
    pairDot (assemble k i v P) (assemble k i w Q) =
      v ⬝ᵥ w + ∑ j ∈ Finset.univ.erase i, P j ⬝ᵥ Q j := by
  rw [pairDot, Fintype.sum_option, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← add_assoc]
  congr 1
  · simpa only [assemble, if_true] using active_dot (k i) v w
  · refine Finset.sum_congr rfl fun j hj => ?_
    simp only [assemble, if_neg (Finset.mem_erase.mp hj).1]

private def pieceMap (a : ℝ) (k : Levels r) (i : Fin r) (F : Surface) (p : Point r) :
    Space r := assemble k i (F (pick i p)) (fun j => orbit a (k j) (pick j p))

private theorem pieceMap_smooth {F : Surface} {p : Point r} (a : ℝ) (k : Levels r)
    (hF : ContDiffAt ℝ ∞ F (pick i p)) :
    ContDiffAt ℝ ∞ (pieceMap a k i F) p := by
  have h := hF.comp p (pick i).contDiff.contDiffAt
  apply contDiffAt_pi.mpr
  intro j
  cases j with
  | none => exact axialPair.contDiff.contDiffAt.comp p h
  | some j =>
    by_cases hj : j = i
    · simp only [pieceMap, assemble, if_pos hj]
      exact (angularPair (k i)).contDiff.contDiffAt.comp p h
    · simp only [pieceMap, assemble, if_neg hj]
      exact ((orbit_smooth a (k j)).comp (pick j).contDiff).contDiffAt

private theorem pieceMap_deriv {F : Surface} {p : Point r} (a : ℝ) (k : Levels r)
    (hF : ContDiffAt ℝ ∞ F (pick i p)) (x : Point r) :
    fderiv ℝ (pieceMap a k i F) p x =
      assemble k i (fderiv ℝ F (pick i p) (pick i x))
        (fun j => fderiv ℝ (orbit a (k j)) (pick j p) (pick j x)) := by
  have hd := differentiableAt_pi.mp
    ((pieceMap_smooth a k hF).differentiableAt (by simp))
  have h := (hF.differentiableAt (by simp)).hasFDerivAt.comp p (pick i).hasFDerivAt
  rw [show fderiv ℝ (pieceMap a k i F) p = _ from fderiv_pi hd]
  funext j
  simp only [ContinuousLinearMap.pi_apply]
  cases j with
  | none =>
    change fderiv ℝ (axialPair ∘ (F ∘ pick i)) p x = _
    rw [(axialPair.hasFDerivAt.comp p h).fderiv]
    rfl
  | some j =>
    by_cases hj : j = i
    · simp only [pieceMap, assemble, if_pos hj]
      change fderiv ℝ (angularPair (k i) ∘ (F ∘ pick i)) p x = _
      rw [((angularPair (k i)).hasFDerivAt.comp p h).fderiv]
      rfl
    · simp only [pieceMap, assemble, if_neg hj]
      change fderiv ℝ (orbit a (k j) ∘ pick j) p x = _
      rw [(((orbit_smooth a (k j)).differentiable (by simp) _).hasFDerivAt.comp p
        (pick j).hasFDerivAt).fderiv]
      rfl

private theorem pieceMap_metric {F : Surface} {p : Point r} (ha : 0 < a)
    (hF : ContDiffAt ℝ ∞ F (pick i p))
    (hmet : ∀ x y, fderiv ℝ F (pick i p) x ⬝ᵥ fderiv ℝ F (pick i p) y =
       (1 - passive k i * (radius a (k i))^2 * Real.exp (2*p.1))*x.1*y.1 +
       Real.exp (2*p.1)*x.2*y.2) (x y : Point r) :
    pairDot (fderiv ℝ (pieceMap a k i F) p x) (fderiv ℝ (pieceMap a k i F) p y) =
      metric p x y := by
  rw [pieceMap_deriv a k hF, pieceMap_deriv a k hF, pairDot_assemble, hmet, passive_sum]
  simp only [orbit_metric ha, pick_apply, metric, Finset.sum_add_distrib]
  rw [← Finset.add_sum_erase _ (fun j => x.2 j * y.2 j) (Finset.mem_univ i)]
  simp only [← Finset.sum_mul, mul_assoc (Real.exp (2*p.1)) (x.2 _),
    ← Finset.mul_sum]
  ring

/-- The controlled transition and every passive circle have an integer
number of periods over the horizontal displacement 2πa. -/
private theorem pieceMap_periodic {F : Surface} (ha : 0 < a)
    (hper : ∀ t, Function.Periodic (fun x => F (t,x)) (2*Real.pi*radius a (k i)))
    (z : Fin r → ℤ) (p : Point r) :
    pieceMap a k i F (shiftX a z p) = pieceMap a k i F p := by
  unfold pieceMap
  apply congrArg₂ (assemble k i)
  · exact common_period (hper p.1) (z i) (p.2 i)
  · funext j
    exact common_period (orbit_periodic ha (k j) p.1) (z j) (p.2 j)

private theorem axialPair_endMap (k : Levels r) (i : Fin r) (a : ℝ)
    (m : ℕ) (p : Point r) :
    axialPair (endMap (passive k i) (radius a (k i)) m (pick i p)) =
      collar a (relevel k i m) p none := by
  simp only [collar, radialSum_relevel]
  funext j
  fin_cases j <;> rfl

private theorem angularPair_endMap (k : Levels r) (i : Fin r) (a : ℝ)
    (m : ℕ) (p : Point r) :
    angularPair (k i) (endMap (passive k i) (radius a (k i)) m (pick i p)) =
      collar a (relevel k i m) p (some i) := by
  rw [collar, relevel, Function.update_self]
  funext j
  fin_cases j
  · change (-1:ℝ)^(k i) * circle (radius a (k i)) m p.1 (p.2 i) 0 =
      circle a (k i+m) p.1 (p.2 i) 0
    simp only [circle, radius_add, pow_add, Matrix.cons_val_zero]
    ring
  · change circle (radius a (k i)) m p.1 (p.2 i) 1 = circle a (k i+m) p.1 (p.2 i) 1
    simp only [circle, radius_add, Matrix.cons_val_one]

/-- On a collar the same translation in the two active pairs works for
all transverse coordinates. The passive pairs are left unchanged. -/
private theorem pieceMap_end {F : Surface} {p : Point r} {m : ℕ} {v : Vec}
    (he : F (pick i p) =
      endMap (passive k i) (radius a (k i)) m (pick i p) + v) :
    pieceMap a k i F p = collar a (relevel k i m) p + assemble k i v 0 := by
  unfold pieceMap
  rw [he]
  funext j
  rw [Pi.add_apply]
  cases j with
  | none =>
    simp only [assemble, map_add, axialPair_endMap]
  | some j =>
    by_cases hj : j = i
    · subst j
      simp only [assemble, if_true, map_add, angularPair_endMap]
    · simp only [assemble, if_neg hj, collar, relevel, Function.update_of_ne hj,
        Pi.zero_apply, add_zero]
      rfl

private theorem piece_of_transition (ha : 0 < a)
    (h : Transition (passive k i) (radius a (k i)) b c) :
    Piece a b c k (increment k i) := by
  obtain ⟨F,v,w,hs,hm,hp,hb,hc⟩ := h
  refine ⟨pieceMap a k i F, assemble k i v 0, assemble k i w 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro p ht
    exact pieceMap_smooth a k (hs (pick i p) ht)
  · intro p ht
    exact pieceMap_metric ha (hs (pick i p) ht) (hm (pick i p) ht)
  · intro z p _
    exact .of_forall (pieceMap_periodic ha hp z)
  · intro p ht
    filter_upwards [((pick i).continuous.tendsto p).eventually (hb (pick i p) ht)] with q hq
    simpa only [relevel_zero] using pieceMap_end hq
  · intro p ht
    filter_upwards [((pick i).continuous.tendsto p).eventually (hc (pick i p) ht)] with q hq
    exact pieceMap_end hq

private theorem tendsto_radius (m : ℕ) :
    Tendsto (fun a => radius a m) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  have hc : Continuous (fun a => radius a m) := by
    unfold radius
    fun_prop
  have h := (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto_nhdsWithin
    (t := Ioi 0) (fun _ ha => radius_pos ha m)
  simpa only [radius, zero_div] using h

/-- In §11 the radial contribution of the unchanged coordinates is
B times the square of the active radius. Fixing the levels first makes
B independent of the small common radius a, even for an empty passive sum. -/
theorem canChange_of_transition (h : CanTransition) (r : ℕ) : CanChange r := by
  intro b c hbc k i
  have ht := h (passive k i) (passive_nonneg k i) b c hbc
  filter_upwards [self_mem_nhdsWithin, (tendsto_radius (k i)).eventually ht] with a ha htr
  exact piece_of_transition ha htr

end HyperbolicSpace.Blocks
