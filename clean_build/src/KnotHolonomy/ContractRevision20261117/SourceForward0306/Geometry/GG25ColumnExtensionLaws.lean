import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ColumnComparison
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Axis
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG13 Geometry.GG14 Geometry.GG15Transport Geometry.GG16 Geometry.GG24Overlap
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry

local instance : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (p : Completion.Surface d)
  (z : Model 4) (hz : z∈actualStrictTail S p)



theorem actualComparedColumnExtension_parallel
    (G : Model 4 → AdjointModel) (x0 : Model 4)
    (hx0 : x0∈fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz))
    (x : Model 4) (hx : x∈fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz))
    (v : Model 4) :
    fderiv ℝ (actualComparedColumnExtension S hS hAb p z hz G x0 hx0) x v +
      actualReferenceCoverCoefficients S hS p x v
        (actualComparedColumnExtension S hS hAb p z hz G x0 hx0 x)=0 :=
  actualFlatMetricVector_parallel S hS hAb p z hz x hx v
    ((actualFlatMetricFrame S hS hAb p z hz x0 hx0).symm (G x0))

theorem actualComparedColumnExtension_initial
    (G : Model 4 → AdjointModel) (x0 : Model 4)
    (hx0 : x0∈fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz)) :
    actualComparedColumnExtension S hS hAb p z hz G x0 hx0 x0=G x0 := by
  change (actualFlatMetricFrame S hS hAb p z hz x0 hx0)
    ((actualFlatMetricFrame S hS hAb p z hz x0 hx0).symm (G x0))=G x0
  exact LinearIsometryEquiv.apply_symm_apply _ _

#print axioms actualComparedColumnExtension_parallel
#print axioms actualComparedColumnExtension_initial
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Axis
