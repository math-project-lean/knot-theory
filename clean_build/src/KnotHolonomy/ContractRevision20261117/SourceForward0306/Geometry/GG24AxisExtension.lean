import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24OverlapTransition
import Mathlib.Analysis.Calculus.MeanValue
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24Overlap
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG13 Geometry.GG14 Geometry.GG15Transport Geometry.GG16
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
local instance : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (p : Completion.Surface d)
  (z w : Model 4) (hz : z∈actualStrictTail S p) (hw : w∈actualStrictTail S p)

/-- Actual axis-box frame with a fixed actual overlap transition. The formula
is defined on the full native box, not just its punctured part. -/
def actualAxisExtendedColour (x0 : Model 4)
    (hx0 : x0 ∈ actualFrameOverlap S hS hAb p z w hz hw)
    (a : AdjointModel) (x : Model 4) : AdjointModel :=
  actualLocalColourField S hS p z x
    (actualOverlapTransition S hS hAb p z w hz hw x0 hx0 a)

theorem actualAxisExtendedColour_smooth (x0 : Model 4)
    (hx0 : x0 ∈ actualFrameOverlap S hS hAb p z w hz hw) (a : AdjointModel) :
    ContDiffOn ℝ ∞ (actualAxisExtendedColour S hS hAb p z w hz hw x0 hx0 a)
      (fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz)) := by
  have h := (actualLocalColourField_smooth S hS p z hz.1).mono
    (actualFlatMetricBox_in_metric S hS hAb p z hz)
  exact h.clm_apply contDiffOn_const

theorem actualAxisExtendedColour_parallel (x0 : Model 4)
    (hx0 : x0 ∈ actualFrameOverlap S hS hAb p z w hz hw)
    (a : AdjointModel) (x : Model 4)
    (hx : x ∈ fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz))
    (v : Model 4) :
    fderiv ℝ (actualAxisExtendedColour S hS hAb p z w hz hw x0 hx0 a) x v +
      actualReferenceCoverCoefficients S hS p x v
        (actualAxisExtendedColour S hS hAb p z w hz hw x0 hx0 a x) = 0 :=
  actualFlatMetricVector_parallel S hS hAb p z hz x hx v
    (actualOverlapTransition S hS hAb p z w hz hw x0 hx0 a)

theorem actualAxisExtendedColour_overlap (x0 : Model 4)
    (hx0 : x0 ∈ actualFrameOverlap S hS hAb p z w hz hw)
    (a : AdjointModel) (x : Model 4)
    (hx : x ∈ actualFrameOverlap S hS hAb p z w hz hw) :
    actualAxisExtendedColour S hS hAb p z w hz hw x0 hx0 a x =
      actualLocalColourField S hS p w x a :=
  actualOverlapTransition_constant_glue S hS hAb p z w hz hw x0 x hx0 hx a

/-- The full extension remains an actual isometric frame, including axis points. -/
def actualAxisExtendedFrame (x0 : Model 4)
    (hx0 : x0 ∈ actualFrameOverlap S hS hAb p z w hz hw)
    (x : Model 4)
    (hx : x ∈ fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz)) :
    AdjointModel ≃ₗᵢ[ℝ] AdjointModel :=
  (actualOverlapTransition S hS hAb p z w hz hw x0 hx0).trans
    (actualFlatMetricFrame S hS hAb p z hz x hx)

theorem actualAxisExtendedFrame_apply (x0 : Model 4)
    (hx0 : x0 ∈ actualFrameOverlap S hS hAb p z w hz hw)
    (x : Model 4)
    (hx : x ∈ fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz))
    (a : AdjointModel) :
    actualAxisExtendedFrame S hS hAb p z w hz hw x0 hx0 x hx a =
      actualAxisExtendedColour S hS hAb p z w hz hw x0 hx0 a x := rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24Overlap
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24Overlap.actualAxisExtendedColour_smooth
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24Overlap.actualAxisExtendedColour_parallel
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24Overlap.actualAxisExtendedColour_overlap
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24Overlap.actualAxisExtendedFrame_apply
