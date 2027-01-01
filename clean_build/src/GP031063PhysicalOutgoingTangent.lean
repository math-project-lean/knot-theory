import GP031063PhysicalOutgoingPointV2
import GP031063AxisTubeSmoothV2
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031063
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Outgoing809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Repair809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809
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
open SourceActualCapCyclicCover



open SourceInteriorEuclideanCharts SourceCapHalfspaceModel SourceActualCapNormalCharts

open Geometry.GG02.OutgoingFields809 Geometry.GG02.Outgoing809
open SourceCapFilledSmoothManifold SourceCapFullDiskTransition

open SourceCapFilledTubeDiffeomorph SourceCapNativeTubeDiffeomorph SourceActualCapContractibleCharts
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Repair809
variable (hn : 0<n) (p : CapSurface x)
variable (hm : (Sum.inr p : CapFilledCarrier x d n) ∈ actual962FullPiece x d n)
set_option quotPrecheck false
local notation "q" => (⟨Sum.inr p,hm⟩ : actual962FullPiece x d n)
local notation "j" => actual962Chart x d n hn q

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open KnotHolonomy.Geometry.SurfaceLocalGeometry
theorem outgoingAxisSurfaceParameter_smooth :
    ContMDiff (𝓡 2) boundaryModel ∞ (outgoingAxisSurfaceParameter x d n hn p hm) := by
  apply (ContMDiff.subtypeVal_comp_iff _ _).mp
  change ContMDiff (𝓡 2) boundaryModel ∞
    (fun z : outgoingAxisDomain x d n hn p hm => (outgoingAxisFullParameter x d n hn p hm z).1.val)
  exact contMDiff_subtype_val.comp (outgoingAxisFullParameter_smooth x d n hn p hm).fst

theorem outgoing_axis_projection_tangent :
    letI := actualPieceChartedSpace x d S.completion
    let F := fun z : outgoingAxisDomain x d n hn p hm =>
      (actual962ChartAtAxis x d n S hn p hm).projection (physicalPlaneIn z.val)
    let K := fun z : outgoingAxisDomain x d n hn p hm =>
      (pushedOutgoingToFull x d S.completion (outgoingAxisSurfaceParameter x d n hn p hm z)).val
    ContMDiff (𝓡 2) (𝓡 4) ∞ F ∧ ∀z, mfderiv (𝓡 2) (𝓡 4) F z = mfderiv (𝓡 2) (𝓡 4) K z := by
  let := actualPieceChartedSpace x d S.completion
  have he := funext (outgoingAxis_projection_point x d n S hn p hm)
  dsimp only
  rw [he]
  exact ⟨(outgoingFull_ambient_smooth x d S.completion (actual_same_completion x d n S)).comp
    (outgoingAxisSurfaceParameter_smooth x d n hn p hm),fun _=>rfl⟩
#print axioms outgoingAxisSurfaceParameter_smooth
#print axioms outgoing_axis_projection_tangent
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031063
