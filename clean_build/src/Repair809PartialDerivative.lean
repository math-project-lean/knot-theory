import Mathlib.Geometry.Manifold.LocalDiffeomorph
noncomputable section
set_option autoImplicit false
open Function
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Repair809
variable {E F H K M N : Type*}
 [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F]
 [TopologicalSpace H] [TopologicalSpace K]
 (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)
 [TopologicalSpace M] [ChartedSpace H M]
 [TopologicalSpace N] [ChartedSpace K N]
/-- New-generation proof from the preserved Mathlib local-diffeomorphism
primitive. This is not a recovery of the missing Partial865Derivative bytes. -/
theorem repaired809_partial_derivative_injective
 (P : PartialDiffeomorph I J M N ∞) (x : M) (hx : x ∈ P.source) :
 Injective (mfderiv I J P x) := by
 let h := P.isLocalDiffeomorphAt I J ∞ hx
 let L := h.mfderivToContinuousLinearEquiv (by simp)
 have he : L.toContinuousLinearMap = mfderiv I J P x :=
  h.mfderivToContinuousLinearEquiv_coe (by simp)
 rw [←he]
 exact L.injective
#print axioms repaired809_partial_derivative_injective
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Repair809
