import P026NoncapBundle
import P026SelectedCoefficients
import P026RetainedFullConnection

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.G5R812
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open GG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (n : ℕ)
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261020.PositiveWeightSupply Completion
open Manifold
open scoped ContDiff Manifold
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open GG13 GG17
open MeasureTheory
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG13CoverNative GG17 GG20 GG24 GG25Canonical
open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
open ASDNormalConventions SourceCapBranchedCarrier SourceActualSeifertCap

open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricPieces001
open GG06 GG25Canonical
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetric001
open scoped BigOperators
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
open SourceUnknotNormalCoordinates SourceCapBranchedTopology SourceNativeDiskPositiveLift
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover
set_option allowUnsafeReducibility true in
attribute [local reducible] axisBox fullDisk
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff

local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G


open Geometry.GG02 SourceActualCapEvenlyCovered
open scoped ENNReal
open SourceActualIncomingBallNative001
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩


open GG09Selected1061
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

open Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809

open SourceCornerChartMeasure

open GG08Reentry1031

open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG02.Reentry987
open Geometry.GG02.OriginalBeta809 GG08Reentry1029

open Geometry.GG02.Reentry996 Geometry.GG13 Geometry.GG17
open KnotHolonomy.ContractRevision20261109 SourceFiniteFourier SourceActualCapNativeCoverTransition
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)





set_option maxRecDepth 4096


namespace P026NoncapBundle
open P026Connection P026Ordinary P026OrdinaryCurvature
namespace Arrow
variable {x d n S} {hn : 0 < n} {β : ℝ} {i j : Index x d n S}

theorem coefficients_transition (hS : S.GeometryConditions)
    (A : Arrow x d n S hn β i j) (u : E4) (hu : u ∈ A.base.source)
    (v : E4) (T : AdjointModel) :
    modelCoefficients x d S hS hn β (.inr (.inr j)) (A.base u) (fderiv ℝ A.base u v)
      (A.transition u T) =
    A.transition u (modelCoefficients x d S hS hn β (.inr (.inr i)) u v T) -
      fderiv ℝ (fun w => (A.transition w).toContinuousLinearEquiv.toContinuousLinearMap) u v T := by
  rcases i with ⟨p,a⟩ | ⟨p,a⟩ <;> rcases j with ⟨q,b⟩ | ⟨q,b⟩
  · exact P026RetainedFullConnection.coefficients_transition hS A.rrArrow u hu v T
  · change actualCoefficients x d S β q b (A.base u) (fderiv ℝ A.base u v)
      (A.roArrow.transition u T) = _
    rw [actualCoefficients_on x d S β q b ⟨A.base u,A.target (A.base.map_source hu)⟩]
    exact P026RetainedOrdinaryConnection.coefficients_transition hS A.roArrow u hu v T
  · change retained809Coefficients x d S hS q b (A.base u) (fderiv ℝ A.base u v)
      (A.orArrow.transition u T) =
      A.orArrow.transition u (actualCoefficients x d S β p a u v T) - _
    rw [actualCoefficients_on x d S β p a ⟨u,A.source hu⟩]
    exact A.orArrow.coefficients_transition hS u hu v T
  · change actualCoefficients x d S β q b (A.base u) (fderiv ℝ A.base u v) T =
      actualCoefficients x d S β p a u v T -
        fderiv ℝ (fun _ : E4 => ContinuousLinearMap.id ℝ AdjointModel) u v T
    have hleft := congrArg (fun L : E4 →L[ℝ] AdjointModel →L[ℝ] AdjointModel =>
      L (fderiv ℝ A.base u v) T)
      (actualCoefficients_on x d S β q b ⟨A.base u,A.target (A.base.map_source hu)⟩)
    have hright := congrArg (fun L : E4 →L[ℝ] AdjointModel →L[ℝ] AdjointModel => L v T)
      (actualCoefficients_on x d S β p a ⟨u,A.source hu⟩)
    have hcoeff := hleft.trans ((A.ooArrow.coefficients_transform u hu v T).trans hright.symm)
    have hzero : fderiv ℝ (fun _ : E4 => ContinuousLinearMap.id ℝ AdjointModel) u v T = 0 :=
      congrArg (fun L : E4 →L[ℝ] AdjointModel →L[ℝ] AdjointModel => L v T)
        (hasFDerivAt_const (ContinuousLinearMap.id ℝ AdjointModel) u).fderiv
    exact hcoeff.trans ((congrArg (fun z : AdjointModel =>
      actualCoefficients x d S β p a u v T - z) hzero).trans (sub_zero _)).symm

end Arrow
end P026NoncapBundle
end KnotHolonomy.ContractRevision20261117.SourceForward0306
