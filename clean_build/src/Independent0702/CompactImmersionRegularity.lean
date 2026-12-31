import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.Compactness.Compact

/-!
# Compact-uniform persistence of injective spatial derivatives

SOURCE GRADE: Mathlib-only candidate proof source. This worker has not run Lean.
Root records native compilation and theorem acceptance separately.

The partial derivative is the actual derivative of the ambient parameter slice.
Joint smoothness supplies its continuity by precomposing the full derivative
with the fixed spatial inclusion. Finite-dimensionality is needed only for the
source of that derivative, because injectivity is open in operator norm.
No completeness or finite-dimensionality assumption on the codomain is required.
The family F is an explicit generic-helper input, not a replacement for the
original disk data or a claim that AllProperDomain.Goal has been established.
-/

noncomputable section

open Set Function Filter Topology
open scoped ContDiff

set_option autoImplicit false

namespace Independent0702.CompactImmersionRegularity

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The derivative of the actual parameter slice is the full derivative
precomposed with the fixed inclusion v |-> (0,v). -/
theorem slice_fderiv_eq_comp (F : ℝ × E → G) (hF : ContDiff ℝ ∞ F)
    (t : ℝ) (p : E) :
    fderiv ℝ (fun x : E => F (t, x)) p =
      (fderiv ℝ F (t, p)).comp
        ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) := by
  exact ((hF.differentiable (by simp) (t, p)).hasFDerivAt.comp p
    ((hasFDerivAt_const t p).prodMk (hasFDerivAt_id p))).fderiv

/-- Joint smoothness makes the actual spatial derivative continuous jointly
in the parameter and source point. Neither finite dimension nor completeness
is needed for this continuity statement. -/
theorem continuous_slice_fderiv (F : ℝ × E → G) (hF : ContDiff ℝ ∞ F) :
    Continuous (fun q : ℝ × E => fderiv ℝ (fun x : E => F (q.1, x)) q.2) := by
  let i : E →L[ℝ] (ℝ × E) :=
    (0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)
  have hEq :
      (fun q : ℝ × E => fderiv ℝ (fun x : E => F (q.1, x)) q.2) =
        (fun q : ℝ × E => (fderiv ℝ F q).comp i) := by
    funext q
    exact slice_fderiv_eq_comp F hF q.1 q.2
  rw [hEq]
  exact (hF.continuous_fderiv (by simp)).clm_comp_const i

variable [FiniteDimensional ℝ E]

/-- If the zero slice has an injective derivative at every point of a compact
set, then every sufficiently small parameter slice has an injective derivative
at every point of that same compact set, with one common parameter neighborhood.

No injectivity of the zero slice as a function is assumed. -/
theorem compact_slice_fderiv_eventually_injective
    (F : ℝ × E → G) (hF : ContDiff ℝ ∞ F)
    {s : Set E} (hs : IsCompact s)
    (h0 : ∀ p ∈ s, Injective (fderiv ℝ (fun x : E => F (0, x)) p)) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      ∀ p ∈ s, Injective (fderiv ℝ (fun x : E => F (t, x)) p) := by
  have hOpen : IsOpen
      {q : ℝ × E | Injective (fderiv ℝ (fun x : E => F (q.1, x)) q.2)} :=
    ContinuousLinearMap.isOpen_injective.preimage (continuous_slice_fderiv F hF)
  apply hs.eventually_forall_of_forall_eventually
  intro p hp
  exact hOpen.mem_nhds (h0 p hp)

end Independent0702.CompactImmersionRegularity
