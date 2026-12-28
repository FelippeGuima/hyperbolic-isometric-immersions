import Manuscript.Hamilton.Submersion
import Manuscript.Hamilton.Taylor

/-! Hamilton's submersion theorem (Theorem 8.1 of v9i).
The retraction Banach spaces have independent universes. -/
namespace Manuscript.Hamilton

universe u v w z

theorem submersion : metricSubmersion.{u,v,w,z} := by
  intro E _ _ _ F _ _ _ e f he hf U Φ p hU hp hΦ hR
  exact submersion_of_taylor he hf hU hp hΦ hR (taylorControl he hf p hU hp hΦ)

end Manuscript.Hamilton
