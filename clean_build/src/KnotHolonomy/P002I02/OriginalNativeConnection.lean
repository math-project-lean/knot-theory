import KnotHolonomy.P002I02.OriginalNativeAdjoint
import KnotHolonomy.P002I02.OriginalNativeMetric
import KnotHolonomy.P002I02.OriginalUnifiedCoefficientArrows
import KnotHolonomy.P002I02.NativeMetricConnection
import KnotHolonomy.P002I02.MetricLeviCivita

/-! Both connection coefficients on one literal original atlas. The colour
coefficient is read from the same S.nativeAdjoint and S.reference; the tangent
coefficient is the unique Levi-Civita coefficient of the same original metric.
All regularity and first-arrow equations below are conclusions, not inputs. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.P002I02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261117.SourceForward0306 NativeFiniteJets

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

def originalNativeConnection :
    LocalConnectionCoefficients (originalNativeAtlas S) (OriginalNativeColour S) :=
  metricConnectionCoefficients (originalUnifiedCoefficient S hS) (originalNativeMetric S hS)

theorem originalNativeConnection_colour_smooth (i : (originalNativeAtlas S).Chart) :
    ContDiffOn ℝ ∞ ((originalNativeConnection S hS).coefficient i)
      ((originalNativeAtlas S).domain i) :=
  originalUnifiedCoefficient_smooth S hS i

theorem originalNativeConnection_tangent_smooth (i : (originalNativeAtlas S).Chart) :
    ContDiffOn ℝ ∞ ((originalNativeConnection S hS).christoffel i)
      ((originalNativeAtlas S).domain i) :=
  metricChristoffel_smooth (originalNativeMetric S hS) i

theorem originalNativeConnection_primitiveColour :
    PrimitiveColourArrowLaw (originalNativeAdjoint S) (originalNativeConnection S hS) := by
  intro F x hx v a
  change (fderiv ℝ (fun y => (F.linear y).toContinuousLinearEquiv.toContinuousLinearMap) x v) a +
      originalUnifiedCoefficient S hS F.targetChart (F.change x)
        (originalNativeArrowDerivative S F x v) (F.linear x a) =
      F.linear x (originalUnifiedCoefficient S hS F.sourceChart x v a)
  change (fderiv ℝ (fun y => (F.linear y).toContinuousLinearEquiv.toContinuousLinearMap) x v) a +
      originalUnifiedCoefficient S hS F.targetChart (F.change x)
        ((originalNativeArrowDerivative S F x).toContinuousLinearMap v) (F.linear x a) = _
  rw [originalNativeArrowDerivative_eq S F x hx]
  exact originalUnifiedCoefficient_transition_within S hS F x hx v a

theorem originalNativeConnection_primitiveTangent :
    PrimitiveTangentArrowLaw (originalNativeConnection S hS) :=
  metricConnectionCoefficients_primitiveTangent (originalUnifiedCoefficient S hS)
    (originalNativeMetric S hS)

/-- The actual first covariant arrow law, at every tensor degree, is now
derived from the same original data without an hCov input. -/
theorem originalNativeConnection_firstArrow :
    let := S.completion.ambientT2
    ActualFirstCovariantArrowLaw (originalNativeAdjoint S) (originalNativeConnection S hS) := by
  let := S.completion.ambientT2
  exact metricConnectionCoefficients_firstArrow (originalNativeAdjoint S)
    (originalUnifiedCoefficient S hS) (originalNativeMetric S hS)
      (originalNativeConnection_primitiveColour S hS)

theorem originalNativeConnection_readback (i : OriginalNativeChart S)
    (T : ASDAdjoint.Section S.bundle) (hT : ASDAdjoint.SmoothSection S.bundle S.adjoint T)
    (z : OriginalNativeOffAxis S i) (v : Model 4) :
    fderiv ℝ (originalUnifiedReadout S i T) z.val v +
      (originalNativeConnection S hS).coefficient i z.val v (originalUnifiedReadout S i T z.val) =
      originalNativeFrame S i z
        (S.nativeAdjoint.val T (originalNativePoint S i z) (originalNativeTangent S i z v)) :=
  originalUnifiedCoefficient_readback S hS i T hT z v

/-- The coefficient is tied to the original reference itself by its actual
commutator action on every original smooth test section. -/
theorem originalNativeConnection_reference (i : OriginalNativeChart S)
    (T : ASDAdjoint.Section S.bundle) (hT : ASDAdjoint.SmoothSection S.bundle S.adjoint T)
    (s : ASDAdjoint.OriginalSection S.bundle) (hs : ASDAdjoint.SmoothOriginalSection S.bundle s)
    (z : OriginalNativeOffAxis S i) (v : Model 4) :
    ASDAdjoint.AdjointFiber.toEnd _ ((originalNativeFrame S i z).symm
      (fderiv ℝ (originalUnifiedReadout S i T) z.val v +
        (originalNativeConnection S hS).coefficient i z.val v (originalUnifiedReadout S i T z.val)))
          (s (originalNativePoint S i z)) =
      ASDAdjoint.derivativeAction S.bundle S.reference.val.val T s
        (originalNativePoint S i z) (originalNativeTangent S i z v) := by
  rw [originalNativeConnection_readback S hS i T hT z v,
    (originalNativeFrame S i z).symm_apply_apply]
  exact S.nativeAdjoint.property.2 T s hT hs _ _

theorem originalNativeConnection_torsionFree (i : OriginalNativeChart S)
    (x : Model 4) (hx : x ∈ originalNativeDomain S i) (u v : Model 4) :
    (originalNativeConnection S hS).christoffel i x u v =
      (originalNativeConnection S hS).christoffel i x v u :=
  metricChristoffel_torsionFree (originalNativeMetric S hS) i x hx u v

theorem originalNativeConnection_metricCompatible (i : OriginalNativeChart S)
    (x : Model 4) (hx : x ∈ originalNativeDomain S i) (u v w : Model 4) :
    (fderiv ℝ (originalNativeMetricTensor S i) x u) v w =
      originalNativeMetricTensor S i x ((originalNativeConnection S hS).christoffel i x u v) w +
        originalNativeMetricTensor S i x v ((originalNativeConnection S hS).christoffel i x u w) :=
  metricChristoffel_metricCompatible (originalNativeMetric S hS) i x hx u v w

#print axioms originalNativeConnection
#print axioms originalNativeConnection_firstArrow
#print axioms originalNativeConnection_reference
#print axioms originalNativeConnection_metricCompatible

end KnotHolonomy.P002I02
