import Outgoing1002Pair
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1002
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
/-- A genuine local change between two different physical cap charts. -/
def actual950OutgoingOverlap (hn:0<n) (q r:actual962FullPiece x d n) (k:Fin n):
 OpenPartialHomeomorph E4 E4:=
 (actual962Chart x d n hn q).trans
  ((actual950OutgoingDeckHomeo x d n hn k).toOpenPartialHomeomorph.trans
   (actual962Chart x d n hn r).symm)

theorem actual950_outgoing_overlap_source (hn:0<n) (q r:actual962FullPiece x d n) (k:Fin n) (u:E4):
 u∈(actual950OutgoingOverlap x d n hn q r k).source ↔
 u∈(actual962Chart x d n hn q).source ∧
 (capFilledPositiveDeck x d n)^[k.val] (actual962Chart x d n hn q u)∈(actual962Chart x d n hn r).target :=by
 change (u∈(actual962Chart x d n hn q).source ∧
  (True ∧ (capFilledPositiveDeck x d n)^[k.val] (actual962Chart x d n hn q u)∈(actual962Chart x d n hn r).target))↔_
 simp only [true_and]

theorem actual950_outgoing_overlap_readback (hn:0<n) (q r:actual962FullPiece x d n) (k:Fin n)
 (u:E4) (hu:u∈(actual950OutgoingOverlap x d n hn q r k).source):
 actual962Chart x d n hn r (actual950OutgoingOverlap x d n hn q r k u)=
 (capFilledPositiveDeck x d n)^[k.val] (actual962Chart x d n hn q u) :=
 (actual962Chart x d n hn r).right_inv
  ((actual950_outgoing_overlap_source x d n hn q r k u).mp hu).2

theorem actual950_outgoing_overlap_smooth (hn:0<n) (q r:actual962FullPiece x d n) (k:Fin n):
 ContDiffOn ℝ ∞ (actual950OutgoingOverlap x d n hn q r k)
  (actual950OutgoingOverlap x d n hn q r k).source ∧
 ContDiffOn ℝ ∞ (actual950OutgoingOverlap x d n hn q r k).symm
  (actual950OutgoingOverlap x d n hn q r k).target :=by
 let :=capFilledChartedSpace x d n hn
 let j:=outgoing870InverseChartPartial x d n hn (actual962Interior x d n hn q)
 let l:=outgoing870InverseChartPartial x d n hn (actual962Interior x d n hn r)
 let P:=actual950OutgoingOverlap x d n hn q r k
 let F:=capFilledPositiveDeck x d n
 constructor
 · have hj:ContMDiffOn 𝓘(ℝ,E4) (𝓡∂4) ∞ j P.source:=
    j.contMDiffOn_toFun.mono (fun _ hy=>hy.1)
   have hm:MapsTo (F^[k.val] ∘ j) P.source l.target:=fun _ hy=>hy.2.2
   exact contMDiffOn_iff_contDiffOn.mp (l.contMDiffOn_invFun.comp
    ((actual950_outgoing_iterate_smooth x d n hn k.val).comp_contMDiffOn hj) hm)
 · have hl:ContMDiffOn 𝓘(ℝ,E4) (𝓡∂4) ∞ l P.target:=
    l.contMDiffOn_toFun.mono (fun _ hy=>hy.1.1)
   have hm:MapsTo (F^[n-k.val] ∘ l) P.target j.target:=fun _ hy=>hy.2
   exact contMDiffOn_iff_contDiffOn.mp (j.contMDiffOn_invFun.comp
    ((actual950_outgoing_iterate_smooth x d n hn (n-k.val)).comp_contMDiffOn hl) hm)

/-- Arbitrary lifts of one same-X point are joined by this actual smooth local change. -/
theorem actual950_outgoing_pair_local_lift (hn:0<n) (q r:actual962FullPiece x d n)
 (u v:E4) (hu:u∈(actual962Chart x d n hn q).source)
 (hv:v∈(actual962Chart x d n hn r).source)
 (hup:actual962Chart x d n hn q u∈actual962FullPiece x d n)
 (hvp:actual962Chart x d n hn r v∈actual962FullPiece x d n)
 (same:actual962SameX x d n S hn q u=actual962SameX x d n S hn r v) :
 ∃k:Fin n,u∈(actual950OutgoingOverlap x d n hn q r k).source ∧
 actual950OutgoingOverlap x d n hn q r k u=v :=by
 obtain ⟨k,hk,value⟩:=actual950_outgoing_pair_fibre x d n S hn q r u v hv hup hvp same
 refine ⟨k,(actual950_outgoing_overlap_source x d n hn q r k u).mpr ⟨hu,?_⟩,value⟩
 rw [hk]
 exact (actual962Chart x d n hn r).map_source hv
#print axioms actual950_outgoing_overlap_smooth
#print axioms actual950_outgoing_pair_local_lift
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1002
