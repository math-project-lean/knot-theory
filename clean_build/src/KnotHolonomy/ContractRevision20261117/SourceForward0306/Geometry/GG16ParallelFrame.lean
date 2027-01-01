import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13ConsumerActualGG15
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG13 Geometry.GG14 Geometry.GG15Transport
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
local instance : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (p : Completion.Surface d) (z : Model 4) (hz : z ∈ actualStrictTail S p)

def actualFlatMetricRadius : ℝ := min
  (GG15Data.ofActual S hS hAb p z hz).clockRadius
  (GG14Data.ofActual S hS p z hz.1).clockRadius

theorem actualFlatMetricRadius_pos : 0 < actualFlatMetricRadius S hS hAb p z hz :=
  lt_min (GG15Data.ofActual S hS hAb p z hz).clockRadius_pos
    (GG14Data.ofActual S hS p z hz.1).clockRadius_pos

theorem actualFlatMetricBox_in_metric :
    fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz) ⊆
      fixedNativeBox z (GG14Data.ofActual S hS p z hz.1).clockRadius :=
  fixedNativeBox_mono z (min_le_right _ _)

theorem actualFlatMetricBox_in_parallel :
    fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz) ⊆
      fixedNativeBox z (GG15Data.ofActual S hS hAb p z hz).clockRadius :=
  fixedNativeBox_mono z (min_le_left _ _)

/-- Actual original metric frame, on the produced positive strict-tail box.
The box is chosen internally to consume BOTH actual upstream constructions. -/
def actualFlatMetricFrame (x : Model 4)
    (hx : x ∈ fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz)) :
    AdjointModel ≃ₗᵢ[ℝ] AdjointModel :=
  actualLocalColourFrame S hS p z hz.1 x
    (actualFlatMetricBox_in_metric S hS hAb p z hz hx)

theorem actualFlatMetricField_parallel (x : Model 4)
    (hx : x ∈ fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz)) (v : Model 4) :
    covariantDerivative (actualReferenceCoverCoefficients S hS p)
      (actualLocalColourField S hS p z) v x = 0 :=
  (GG15Data.ofActual S hS hAb p z hz).allDirections_parallel
    (ContinuousLinearMap.id ℝ AdjointModel) x
    (actualFlatMetricBox_in_parallel S hS hAb p z hz hx) v

/-- Every one fixed original colour vector, in particular the retained H and
unit root vector once dictionary-bound, satisfies the actual parallel equation.
No parallel frame or smoothness conclusion is an input. -/
theorem actualFlatMetricVector_parallel (x : Model 4)
    (hx : x ∈ fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz))
    (v : Model 4) (a : AdjointModel) :
    fderiv ℝ (fun y => actualLocalColourField S hS p z y a) x v +
      actualReferenceCoverCoefficients S hS p x v (actualLocalColourField S hS p z x a) = 0 := by
  have hx14 := actualFlatMetricBox_in_metric S hS hAb p z hz hx
  have hF := ((actualLocalColourField_smooth S hS p z hz.1).contDiffAt
    ((GG14Data.ofActual S hS p z hz.1).native_open.mem_nhds hx14)).differentiableAt (by simp)
  have hd := hF.hasFDerivAt.clm_apply (hasFDerivAt_const a x)
  have hp := actualFlatMetricField_parallel S hS hAb p z hz x hx v
  have he := congrArg (fun L : ActualModelEnd => L a) hp
  change fderiv ℝ (actualLocalColourField S hS p z) x v a +
    actualReferenceCoverCoefficients S hS p x v (actualLocalColourField S hS p z x a) = 0 at he
  rw [hd.fderiv]
  simpa only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,ContinuousLinearMap.zero_apply,map_zero,zero_add] using he

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16.actualFlatMetricRadius_pos
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16.actualFlatMetricField_parallel
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16.actualFlatMetricVector_parallel
