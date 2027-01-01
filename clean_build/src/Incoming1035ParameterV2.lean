import Selected1028IncomingTensor
noncomputable section
set_option autoImplicit false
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


open SourceActualIncomingMetricRestriction001 SourceActualIncomingGlobalMetric001
open SourceActualIncomingNativeCapDescent001 SourceActualIncomingNativeCapGauge001
namespace GG08Reentry1035
open GG08Reentry1027 GG08Reentry1028 Filter

def incoming1035RegularParameter (center:incomingCapBall) (b:incomingComplementOpen) :
 PartialDiffeomorph (𝓡 4) (𝓡 4) E4 incomingComplementOpen ∞ :=
 (openInclusionPartialDiffeomorph (𝓡 4) incomingCapBall center).symm.trans
  (openInclusionPartialDiffeomorph (𝓡 4) incomingComplementOpen b).symm

theorem incoming1035_parameter_slots (center:incomingCapBall) (b:incomingComplementOpen)
 (z:E4) (hz:z∈(incoming1035RegularParameter center b).source) :
 let e:=(openInclusionPartialDiffeomorph (𝓡 4) incomingCapBall center).symm
 let Q:=incoming1035RegularParameter center b
 (Q z).val=e z ∧
 (mfderiv (𝓡 4) (𝓡 4) (Subtype.val:incomingComplementOpen→incomingCapBall) (Q z)).comp
    (mfderiv (𝓡 4) (𝓡 4) Q z)=mfderiv (𝓡 4) (𝓡 4) e z :=by
 intro e Q
 let inc:=openInclusionPartialDiffeomorph (𝓡 4) incomingComplementOpen b
 have eq:∀y∈Q.source,(Q y).val=e y:=by
  intro y hy
  exact inc.right_inv hy.2
 have germ:(fun y=>(Q y).val)=ᶠ[𝓝 z] e:=by
  filter_upwards [Q.open_source.mem_nhds hz] with y hy
  exact eq y hy
 have hinc:Q z∈inc.source:=by
  rw [openInclusionPartialDiffeomorph_source]
  exact mem_univ _
 have ch:=mfderiv_comp z
  ((inc.contMDiffOn_toFun.contMDiffAt (inc.open_source.mem_nhds hinc)).mdifferentiableAt (by simp))
  ((Q.contMDiffOn_toFun.contMDiffAt (Q.open_source.mem_nhds hz)).mdifferentiableAt (by simp))
 refine ⟨eq z hz,?_⟩
 exact ch.symm.trans germ.mfderiv_eq
#print axioms incoming1035_parameter_slots
end GG08Reentry1035
end KnotHolonomy.ContractRevision20261117.SourceForward0306
