import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24AxisExtension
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


theorem actualAxisExtendedColour_contDiffAt_center (x0 : Model 4)
    (hx0 : x0 ∈ actualFrameOverlap S hS hAb p z w hz hw) (a : AdjointModel) :
    ContDiffAt ℝ ∞ (actualAxisExtendedColour S hS hAb p z w hz hw x0 hx0 a) z := by
  apply (actualAxisExtendedColour_smooth S hS hAb p z w hz hw x0 hx0 a).contDiffAt
  exact (fixedNativeBox_isOpen z _).mem_nhds
    (fixedNativeBox_center z (actualFlatMetricRadius_pos S hS hAb p z hz))

/-- No auxiliary punctured comparison point remains in the full extension. -/
theorem actualAxisExtendedColour_independent_point (x0 x1 : Model 4)
    (hx0 : x0 ∈ actualFrameOverlap S hS hAb p z w hz hw)
    (hx1 : x1 ∈ actualFrameOverlap S hS hAb p z w hz hw) (a : AdjointModel) :
    actualAxisExtendedColour S hS hAb p z w hz hw x0 hx0 a =
      actualAxisExtendedColour S hS hAb p z w hz hw x1 hx1 a := by
  unfold actualAxisExtendedColour
  rw [actualOverlapTransition_constant S hS hAb p z w hz hw x0 x1 hx0 hx1]

/-- Internal API only: once a punctured global field has actually been identified
with this produced local frame, the same formula supplies its extension on the
specified overlap. This does not manufacture that global identification. -/
theorem actualIdentifiedField_extension
    (G : Model 4 → AdjointModel) (U : Set (Model 4)) (a : AdjointModel)
    (hU : U ⊆ actualFrameOverlap S hS hAb p z w hz hw)
    (hG : EqOn G (fun x => actualLocalColourField S hS p w x a) U)
    (x0 : Model 4) (hx0 : x0 ∈ actualFrameOverlap S hS hAb p z w hz hw) :
    EqOn G (actualAxisExtendedColour S hS hAb p z w hz hw x0 hx0 a) U ∧
    ContDiffAt ℝ ∞ (actualAxisExtendedColour S hS hAb p z w hz hw x0 hx0 a) z := by
  constructor
  · intro x hx
    exact (hG hx).trans (actualAxisExtendedColour_overlap S hS hAb p z w hz hw x0 hx0 a x (hU hx)).symm
  · exact actualAxisExtendedColour_contDiffAt_center S hS hAb p z w hz hw x0 hx0 a

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24Overlap
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24Overlap.actualAxisExtendedColour_contDiffAt_center
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24Overlap.actualAxisExtendedColour_independent_point
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24Overlap.actualIdentifiedField_extension
