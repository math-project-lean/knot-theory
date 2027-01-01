import Repair809RegularXregConsumer
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Repair809
namespace RegularTransition809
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



open SourceActualBallSmoothAtlas SourceActualBallSmoothInclusion SourceCapFilledChartEmbedding
open SourceCapHalfspaceModel SourceInteriorEuclideanCharts SourceCapFilledChartedSpace



include S
/-- Two actual outgoing regular coordinate germs over the same original point
have a genuine C-infinity transition through the literal Xreg. -/
theorem actual_regular_transition (hn:0<n) (q r:capInteriorOpen x d n hn)
 (y z:E4)
 (hy:y∈(outgoing870InverseChartPartial x d n hn q).source)
 (hz:z∈(outgoing870InverseChartPartial x d n hn r).source)
 (ry:outgoing870InverseChartPartial x d n hn q y∈range (capCoverInclusion x d n))
 (rz:outgoing870InverseChartPartial x d n hn r z∈range (capCoverInclusion x d n))
 (b:outgoingComplementOpen x d)
 (ey:(capBranchedProjection x d n (outgoing870InverseChartPartial x d n hn q y)).val=b.val.val)
 (ez:(capBranchedProjection x d n (outgoing870InverseChartPartial x d n hn r z)).val=b.val.val):
 ∃T:PartialDiffeomorph (𝓡 4) (𝓡 4) E4 E4 ∞,
 y∈T.source ∧ T y=z ∧
 ∀t∈T.source,
 (capBranchedProjection x d n (outgoing870InverseChartPartial x d n hn q t)).val=
 (capBranchedProjection x d n (outgoing870InverseChartPartial x d n hn r (T t))).val:=by
 letI:=S.completion.ambientCharts
 letI:=S.completion.ambientManifold
 obtain ⟨P,py,pl⟩:=repair809_regular_coordinate_Xreg x d n S hn q y hy ry b ey
 obtain ⟨Q,qz,ql⟩:=repair809_regular_coordinate_Xreg x d n S hn r z hz rz b ez
 have pe:P y=outgoingComplementInclusion x d S.completion b:=by
   obtain ⟨c,hc,he⟩:=pl y py
   have cb:c=b:=Subtype.ext (Subtype.ext (he.trans ey))
   simpa only [cb] using hc
 have qe:Q z=outgoingComplementInclusion x d S.completion b:=by
   obtain ⟨c,hc,he⟩:=ql z qz
   have cb:c=b:=Subtype.ext (Subtype.ext (he.trans ez))
   simpa only [cb] using hc
 have same:P y=Q z:=pe.trans qe.symm
 let T:=P.trans Q.symm
 have yt:y∈T.source:=by
   refine ⟨py,?_⟩
   change P y∈Q.target
   rw [same]
   exact Q.map_source qz
 have tv:T y=z:=by
   change Q.symm (P y)=z
   rw [same]
   exact Q.left_inv qz
 refine ⟨T,yt,tv,?_⟩
 intro t ht
 have qt:Q.symm (P t)∈Q.source:=Q.map_target ht.2
 obtain ⟨c,hc,ec⟩:=pl t ht.1
 obtain ⟨d',hd,ed⟩:=ql (Q.symm (P t)) qt
 have eqP:Q (Q.symm (P t))=P t:=Q.right_inv ht.2
 have cd:c=d':=by
   have h:outgoingComplementInclusion x d S.completion c=outgoingComplementInclusion x d S.completion d':=hc.symm.trans (eqP.symm.trans hd)
   exact (outgoingComplementInclusion_isOpenEmbedding x d S.completion).injective h
 exact ec.symm.trans ((congrArg (fun a:outgoingComplementOpen x d=>a.val.val) cd).trans ed)
#print axioms actual_regular_transition
end RegularTransition809
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Repair809
