import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNativeZero
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndCartan
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13StrictEndLocation
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13StrictTailZero
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020
open NativeGlobalChartFields NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open GG13 GG13CoverNative GG13EndCartan GG13StrictEndLocation
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- Original early hS/hAb alone supply the actual selected cover curvature
zero off-axis in the strict tail. The physical end is located, not assumed. -/
theorem original_selected_cover_offAxis_strictTail_zero
    (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
    (p : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart)
    (hz : z.val ∈ actualStrictTail S p) :
    actualCoverCurvatureOperator (actualReferenceCoverCoefficients S hS p) z.val = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let q := coverPoint nu (S.atlas.charts p).chart z
  obtain ⟨side,hq⟩ := actualStrictTail_coverPoint_physicalEnd S p z hz
  have ht : 1 < actualAttachedTime d q.val := actualStrictTail_coverPoint_time S p z hz
  let anchor : physicalEndOpen S.completion side := ⟨q,hq⟩
  obtain ⟨X,hX,hGerm⟩ := exists_globalFixedChartFields (n := 4) q
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  exact actual_cover_operator_zero_of_fundamental S hS p z X hX hGerm
    (fun i j s hs => original_native_end_Cartan_zero S hS hAb side anchor q hq ht s hs X hX hGerm i j) v w

/-- Axis points are retained: the actual smooth operator extends the proved
strict-tail off-axis zero by the existing actual density theorem. -/
theorem original_selected_cover_strictTail_zero_all_slots
    (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
    (p : Completion.Surface d) (z : Model 4) (hz : z ∈ actualStrictTail S p)
    (v w : Model 4) :
    actualCoverCurvatureOperator (actualReferenceCoverCoefficients S hS p) z v w = 0 := by
  exact actualSelectedCurvature_strictTail_all_slots S hS p
    (fun x ht => original_selected_cover_offAxis_strictTail_zero S hS hAb p x ⟨x.property.1,ht⟩)
    z hz v w

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13StrictTailZero
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13StrictTailZero.original_selected_cover_offAxis_strictTail_zero
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13StrictTailZero.original_selected_cover_strictTail_zero_all_slots
