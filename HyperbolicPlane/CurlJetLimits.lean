import HyperbolicPlane.TangentJetLimits
import HyperbolicPlane.CramerObservation
import HyperbolicPlane.CurlPolynomial

/-! Uniform jet convergence for the cleared curl under the normalized Cramer solve.
Only the fixed frame determinant is inverted; the possibly vanishing limiting det Q
occurs polynomially throughout. -/
noncomputable section
open Real
open scoped ContDiff Matrix Topology
namespace HyperbolicPlane.Profiles

open private leadingFrame_rows from HyperbolicPlane.FrameConvergence

def cramerDatum (T U : Plane → V 4) (p : Plane) : CramerInput :=
  (((T p,dt T p),(U p,dt U p)),dx U p)

def limitDatum (g : Geometry) (c : Cell) := cramerDatum (fun p => seedY g.seed g.c p.1) (modelTangent g c)
def fastDatum (F : Surface) (N : ℕ) (c : Cell) := cramerDatum (timeTangent F N c) (normalizedTangent F N c)

private theorem observation_leading (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (c : Cell) (p : Plane) :
    observationFrame (limitDatum g c p) = (leadingFrame g c p.1 p.2).transpose := by
  exact congrArg Matrix.transpose (leadingFrame_rows g hg c p).symm

private theorem true_leading (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (c : Cell) (p : Plane) :
    (observationFrame (limitDatum g c p))⁻¹ *ᵥ -(limitDatum g c p).2 = leadingRelation g c p.1 p.2 := by
  rw [observation_leading g hg]
  unfold leadingRelation
  have h := ((modelTangent_growth g hg).smooth c).differentiable (by simp) p
  exact congrArg (fun w => (leadingFrame g c p.1 p.2).transpose⁻¹ *ᵥ -w)
    (h.hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv.symm

def protectedFast (δ : ℝ) (F : Surface) (N : ℕ) (c : Cell) := observedCramer δ ∘ fastDatum F N c
def protectedLeading (δ : ℝ) (g : Geometry) (c : Cell) := observedCramer δ ∘ limitDatum g c

theorem protectedCramer_limit (δ : ℝ) (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (L : ℕ) (hL : 1 ≤ L) :
    let F := (constructed g.seed g.speed g.c g.E).F L
    ProfileJetLimit (fun n => protectedFast δ (F n) n) (protectedLeading δ g) := by
  obtain ⟨hT,hU⟩ := tangent_jet_limits g hg L hL
  exact (((hT.pair (hT.derivAxis 0)).pair (hU.pair (hU.derivAxis 0))).pair (hU.derivAxis 1)).observe
    (observedCramer δ) (observedCramer_smooth δ)

namespace ProfileJetLimit
variable {f h : ℕ → Cell → Plane → ℝ} {b k : Cell → Plane → ℝ}

private theorem mul' (H : ProfileJetLimit f b) (G : ProfileJetLimit h k) :
    ProfileJetLimit (fun n c => f n c * h n c) (fun c => b c*k c) :=
  (H.pair G).observe (fun x : ℝ × ℝ => x.1*x.2) (contDiff_fst.mul contDiff_snd)
private theorem sub' (H : ProfileJetLimit f b) (G : ProfileJetLimit h k) :
    ProfileJetLimit (fun n c => f n c - h n c) (fun c => b c-k c) :=
  (H.pair G).observe (fun x : ℝ × ℝ => x.1-x.2) (contDiff_fst.sub contDiff_snd)
private theorem add' (H : ProfileJetLimit f b) (G : ProfileJetLimit h k) :
    ProfileJetLimit (fun n c => f n c + h n c) (fun c => b c+k c) :=
  (H.pair G).observe (fun x : ℝ × ℝ => x.1+x.2) (contDiff_fst.add contDiff_snd)

private theorem curl {ct cy a b : ℕ → Cell → Plane → ℝ} {ct' cy' a' b' : Cell → Plane → ℝ}
    (ht : ProfileJetLimit ct ct') (hy : ProfileJetLimit cy cy') (ha : ProfileJetLimit a a') (hb : ProfileJetLimit b b') :
    ProfileJetLimit (fun n c => curlPolynomial (ct n c) (cy n c) (a n c) (b n c))
      (fun c => curlPolynomial (ct' c) (cy' c) (a' c) (b' c)) := by
  have v := (ht.sub' (ha.derivAxis 0)).sub' (hb.derivAxis 1)
  have w := hy.sub' (hb.derivAxis 0)
  have H₀ := v.sub' (hb.mul' w)
  have H₁ := (ha.mul' w).sub' (hb.mul' v)
  have D := ha.sub' (hb.mul' hb)
  exact ((D.mul' ((H₁.derivAxis 0).sub' (H₀.derivAxis 1))).sub' ((D.derivAxis 0).mul' H₁)).add' ((D.derivAxis 1).mul' H₀)

end ProfileJetLimit

def normalizedCurl (ε : ℝ) (v : Plane → V 4) := curlPolynomial (fun p => ε*v p 0) (fun p => v p 2)
  (fun p => ε*v p 1) (fun p => v p 3/2)

theorem protectedCurl_limit (δ : ℝ) (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (L : ℕ) (hL : 1 ≤ L) :
    let F := (constructed g.seed g.speed g.c g.E).F L
    ProfileJetLimit (fun n c => normalizedCurl (cosh (cellMidpoint c)/frequency n c) (protectedFast δ (F n) n c))
      (fun c => normalizedCurl 0 (protectedLeading δ g c)) := by
  let F := (constructed g.seed g.speed g.c g.E).F L
  let a := fun n c => protectedFast δ (F n) n c
  let b := protectedLeading δ g
  have hv := protectedCramer_limit δ g hg L hL
  have hc (i : Fin 4) : ProfileJetLimit (fun n c p => a n c p i) (fun c p => b c p i) :=
    hv.observe (fun v => v i) ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).contDiff)
  have hh := (hc 3).observe (fun v : ℝ => v/2) (contDiff_id.div_const _)
  exact ProfileJetLimit.curl (fast_scale_limit.mul' (hc 0)) (hc 2) (fast_scale_limit.mul' (hc 1)) hh

end HyperbolicPlane.Profiles
