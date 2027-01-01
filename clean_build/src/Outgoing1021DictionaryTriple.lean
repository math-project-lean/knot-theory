import Selected1021LiteralTriple
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1021
open GG02 GG02.Outgoing809 GG02.Repair809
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

open GG02.Reentry1002

theorem outgoing1021_iterate_mod (_hn:0<n) (m:ℕ) (z:CapFilledCarrier x d n):
 (capFilledPositiveDeck x d n)^[m] z=(capFilledPositiveDeck x d n)^[m%n] z:=by
 have per:(capFilledPositiveDeck x d n)^[n]=id:=
  funext (capFilledPositiveDeck_iterate_period x d n)
 have eq:(capFilledPositiveDeck x d n)^[m]=(capFilledPositiveDeck x d n)^[m%n]:=by
  conv_lhs => rw [←Nat.mod_add_div m n,Function.iterate_add,Function.iterate_mul,per,Function.iterate_id]
  rfl
 exact congrFun eq z

def outgoing1021BranchSum (hn:0<n) (k l:Fin n):Fin n:=⟨(l.val+k.val)%n,Nat.mod_lt _ hn⟩

/-- Three independently specified original chart/deck dictionaries, with coherent
finite deck labels. The middle actual physical chart cancels on its true target. -/
theorem outgoing1021_original_dictionary_triple (hn:0<n)
 (q r s:actual962FullPiece x d n) (k l:Fin n) (u:E4)
 (hu:u∈(actual950OutgoingOverlap x d n hn q r k).source):
 actual950OutgoingOverlap x d n hn r s l (actual950OutgoingOverlap x d n hn q r k u)=
 actual950OutgoingOverlap x d n hn q s (outgoing1021BranchSum n hn k l) u:=by
 change (actual962Chart x d n hn s).symm
   ((capFilledPositiveDeck x d n)^[l.val]
    (actual962Chart x d n hn r (actual950OutgoingOverlap x d n hn q r k u)))=
  (actual962Chart x d n hn s).symm
   ((capFilledPositiveDeck x d n)^[(l.val+k.val)%n] (actual962Chart x d n hn q u))
 rw [actual950_outgoing_overlap_readback x d n hn q r k u hu,
   ←Function.iterate_add_apply,outgoing1021_iterate_mod x d n hn]
#print axioms outgoing1021_iterate_mod
#print axioms outgoing1021_original_dictionary_triple
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1021
