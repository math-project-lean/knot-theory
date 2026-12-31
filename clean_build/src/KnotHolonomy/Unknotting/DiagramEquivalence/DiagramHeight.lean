import KnotHolonomy.Unknotting.DiagramEquivalence.Diagram
import KnotHolonomy.Unknotting.DiagramEquivalence.HeightInterpolation
import KnotHolonomy.Unknotting.DiagramEquivalence.PlanarLift
import Mathlib.Tactic.NormNum

/-!
# Actual smooth heights realizing the over/under data of a plane diagram

Every crossing preimage has a unique other preimage, by the absence of triple
points. Its over/under label therefore prescribes an unambiguous height `+1`
or `-1`. These finite prescriptions are interpolated by the real parts of
complex Lagrange polynomials. This constructs a smooth height function and
proves that its spatial lift separates every actual double pair.

The prescribed data `nodeHeight` is zero away from crossing preimages. Its
smooth interpolant `diagramHeight` is not required to vanish away from those
preimages; no support condition is assumed or claimed.
-/

noncomputable section
open scoped Manifold ContDiff

namespace KnotHolonomy.Unknotting.DiagramEquivalence
namespace Diagram

/-- The finite set of actual crossing preimages. -/
def crossingNodes (D : Diagram) : Finset Circle := D.finite_crossingPreimages.toFinset

@[simp] theorem mem_crossingNodes (D : Diagram) (p : Circle) :
    p ∈ D.crossingNodes ↔ p ∈ D.crossingPreimages := by
  simp [crossingNodes]

/-- The unique ordered double pair that begins at the given crossing preimage. -/
def crossingAt (D : Diagram) (p : Circle) (hp : p ∈ D.crossingPreimages) :
    OrderedDouble D.curve := by
  let hex := (D.mem_crossingPreimages_iff p).mp hp
  exact ⟨(p, Classical.choose hex), Classical.choose_spec hex⟩

@[simp] theorem crossingAt_fst (D : Diagram) (p : Circle)
    (hp : p ∈ D.crossingPreimages) : (D.crossingAt p hp).val.1 = p := rfl

/-- Choosing an ordered crossing by its first preimage recovers that exact crossing. -/
theorem crossingAt_eq (D : Diagram) (c : OrderedDouble D.curve) :
    D.crossingAt c.val.1 (D.orderedDouble_fst_mem c) = c := by
  apply D.orderedDouble_fst_injective
  rfl

/-- Finite prescribed data: `+1` on an over branch, `-1` on an under branch,
and zero elsewhere. This discontinuous datum is only used at the finite nodes. -/
def nodeHeight (D : Diagram) (p : Circle) : ℝ := by
  classical
  exact if hp : p ∈ D.crossingPreimages then
    if D.over (D.crossingAt p hp) then 1 else -1
  else 0

@[simp] theorem nodeHeight_of_not_mem (D : Diagram) {p : Circle}
    (hp : p ∉ D.crossingPreimages) : D.nodeHeight p = 0 := by
  classical
  simp [nodeHeight, hp]

/-- The height prescribed at the first branch agrees with its actual over label. -/
theorem nodeHeight_at_first (D : Diagram) (c : OrderedDouble D.curve) :
    D.nodeHeight c.val.1 = if D.over c then 1 else -1 := by
  classical
  rw [nodeHeight, dite_eq_left (D.orderedDouble_fst_mem c), D.crossingAt_eq c]

/-- A concrete smooth real height realizing all the finite over/under data. -/
def diagramHeight (D : Diagram) : Circle → ℝ :=
  HeightInterpolation.height D.crossingNodes D.nodeHeight

/-- The height is smooth on the genuine circle manifold. -/
theorem diagramHeight_contMDiff (D : Diagram) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ D.diagramHeight :=
  HeightInterpolation.height_contMDiff D.crossingNodes D.nodeHeight

/-- Exact agreement with the prescribed data at every crossing preimage. -/
theorem diagramHeight_eq_nodeHeight (D : Diagram) {p : Circle}
    (hp : p ∈ D.crossingPreimages) : D.diagramHeight p = D.nodeHeight p :=
  HeightInterpolation.height_apply_of_mem D.nodeHeight ((D.mem_crossingNodes p).mpr hp)

/-- Exact height of the first branch of each genuine double pair. -/
theorem diagramHeight_at_first (D : Diagram) (c : OrderedDouble D.curve) :
    D.diagramHeight c.val.1 = if D.over c then 1 else -1 := by
  rw [D.diagramHeight_eq_nodeHeight (D.orderedDouble_fst_mem c), D.nodeHeight_at_first c]

/-- Exact opposite height of the second branch, derived from label antisymmetry. -/
theorem diagramHeight_at_second (D : Diagram) (c : OrderedDouble D.curve) :
    D.diagramHeight c.val.2 = if D.over c then -1 else 1 := by
  have h := D.diagramHeight_at_first (swapDouble c)
  rw [D.over_swap] at h
  cases ho : D.over c <;> simpa [swapDouble, ho] using h

/-- The constructed height has precisely the specified branch ordering. -/
theorem diagramHeight_gt_iff_over (D : Diagram) (c : OrderedDouble D.curve) :
    D.diagramHeight c.val.1 > D.diagramHeight c.val.2 ↔ D.over c = true := by
  rw [D.diagramHeight_at_first c, D.diagramHeight_at_second c]
  cases D.over c <;> norm_num

/-- Every actual double pair is separated by the constructed smooth height. -/
theorem diagramHeight_separates (D : Diagram) (x y : Circle)
    (hxy : x ≠ y) (hcurve : D.curve x = D.curve y) :
    D.diagramHeight x ≠ D.diagramHeight y := by
  let c : OrderedDouble D.curve := ⟨(x, y), hxy, hcurve⟩
  have hx := D.diagramHeight_at_first c
  have hy := D.diagramHeight_at_second c
  change D.diagramHeight x = _ at hx
  change D.diagramHeight y = _ at hy
  rw [hx, hy]
  cases D.over c <;> norm_num

/-- The actual spatial curve obtained from the plane diagram and the constructed height. -/
def spaceCurve (D : Diagram) : Circle → PlanarLift.Space :=
  PlanarLift.lift D.curve D.diagramHeight

@[simp] theorem projection_spaceCurve (D : Diagram) (p : Circle) :
    PlanarLift.projection (D.spaceCurve p) = D.curve p :=
  PlanarLift.projection_lift D.curve D.diagramHeight p

/-- The spatial realization is smooth. -/
theorem spaceCurve_contMDiff (D : Diagram) :
    ContMDiff (𝓡 1) 𝓘(ℝ, PlanarLift.Space) ∞ D.spaceCurve :=
  PlanarLift.lift_contMDiff D.smooth D.diagramHeight_contMDiff

/-- No two distinct circle points coincide in the spatial realization. -/
theorem spaceCurve_injective (D : Diagram) : Function.Injective D.spaceCurve :=
  PlanarLift.lift_injective D.diagramHeight_separates

/-- Compactness upgrades the smooth injective spatial curve to a closed embedding. -/
theorem spaceCurve_isClosedEmbedding (D : Diagram) : Topology.IsClosedEmbedding D.spaceCurve :=
  PlanarLift.lift_isClosedEmbedding D.smooth D.diagramHeight_contMDiff D.diagramHeight_separates

/-- The spatial realization retains the plane curve's regular differential. -/
theorem spaceCurve_isDiffImmersionAt (D : Diagram) (p : Circle) :
    IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, PlanarLift.Space) D.spaceCurve p :=
  PlanarLift.lift_isDiffImmersionAt D.smooth D.diagramHeight_contMDiff D.regular p

end Diagram
end KnotHolonomy.Unknotting.DiagramEquivalence


