import GP031062TangentReadbackV2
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

def outgoingAxisDomain : TopologicalSpace.Opens E2 :=
  ⟨physicalPlaneIn ⁻¹' actual962NativeDomain x d n hn q,
    (actual962_native_domain_open x d n hn q rfl).preimage physicalPlaneIn.continuous⟩

def outgoingAxisChartPoint (z : outgoingAxisDomain x d n hn p hm) :
    capFilledSmoothTubeImage x d n hn p :=
  ⟨j (physicalPlaneIn z.val),by
    obtain ⟨a,ha,_⟩ := actual966_axis_chart_coordinates x d n hn p hm (physicalPlaneIn z.val) z.property.1
    exact ⟨a,ha⟩⟩

def outgoingAxisFullParameter (z : outgoingAxisDomain x d n hn p hm) :
    CapSmoothFullDomain x d p := by
  let := capFilledChartedSpace x d n hn
  exact (capFilledTubeDiffeomorph x d n hn p).symm (outgoingAxisChartPoint x d n hn p hm z)

theorem outgoingAxisFullParameter_map (z : outgoingAxisDomain x d n hn p hm) :
    capFullChartMap x d n p (outgoingAxisFullParameter x d n hn p hm z) = j (physicalPlaneIn z.val) := by
  let := capFilledChartedSpace x d n hn
  have h := (capFilledTubeDiffeomorph x d n hn p).apply_symm_apply (outgoingAxisChartPoint x d n hn p hm z)
  exact congrArg Subtype.val h

theorem outgoingAxisFullParameter_normal_zero (z : outgoingAxisDomain x d n hn p hm) :
    (outgoingAxisFullParameter x d n hn p hm z).2.val = 0 := by
  let := capFilledChartedSpace x d n hn
  obtain ⟨a,ha,hc⟩ := actual966_axis_chart_coordinates x d n hn p hm (physicalPlaneIn z.val) z.property.1
  have he : a = outgoingAxisFullParameter x d n hn p hm z := by
    apply (capFilledTubeDiffeomorph x d n hn p).injective
    apply Subtype.ext
    exact ha.trans (outgoingAxisFullParameter_map x d n hn p hm z).symm
  rw [←he]
  have h2 := congrArg (fun v : E4 => v 2) hc
  have h3 := congrArg (fun v : E4 => v 3) hc
  obtain ⟨c2,c3⟩ := actual966_normal_slots (capContractibleModelMap x d p a.1).val a.2.val
  rw [c2] at h2
  rw [c3] at h3
  ext i
  fin_cases i
  · exact h2
  · exact h3
#print axioms outgoingAxisFullParameter_map
#print axioms outgoingAxisFullParameter_normal_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031063
