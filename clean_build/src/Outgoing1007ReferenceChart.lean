import Outgoing1007ReferenceCenter
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1007
open GG02.G5R812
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
attribute [local reducible] axisBox fullDisk punctBox axisPlane
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff

local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
set_option allowUnsafeReducibility true in
attribute [local reducible] IncomingNativeFilledSeam ActualOutgoingFilledSeam
open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
open GC03
open SourceActualIncomingBallNative001
open GG02.Reentry994 GG02.Reentry992 GG02.Reentry993 GG02.Reentry983 GG02.Reentry990
open GG06.Rescue809 GG02.OriginalFrame809 GG02.OriginalBeta809 GG02.Reentry984
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
open GG02.Reentry996 GG02.Reentry1002 GG02.Outgoing809 GG02.OriginalWeight809
open GG02.OutgoingFields809
theorem outgoing1007_interior_eq (hn:0<n) (a:axisPlane) (δ:ℝ)
 (L:C(axisBox a δ,ActualOutgoingFilledSeam x d n)) (q₀:axisBox a δ)
 (q:actual962FullPiece x d n) (matched:q.val=(L q₀).val.2):
 actual962Interior x d n hn q=outgoing865SameInteriorLift x d n hn L q₀:=by
 apply Subtype.ext
 exact matched

theorem outgoing1007_chart_value (hn:0<n) (a:axisPlane) (δ:ℝ)
 (L:C(axisBox a δ,ActualOutgoingFilledSeam x d n)) (q₀:axisBox a δ)
 (q:actual962FullPiece x d n) (matched:q.val=(L q₀).val.2)
 (e:Coord 4≃L[ℝ]E4) (z:Coord 4):
 outgoing877CoordinateChart x d n hn (outgoing865SameInteriorLift x d n hn L q₀) e z=
 actual962Chart x d n hn q (e z):=by
 rw [←outgoing1007_interior_eq x d n hn a δ L q₀ q matched]
 rfl

theorem outgoing1007_chart_inverse_value (hn:0<n) (a:axisPlane) (δ:ℝ)
 (L:C(axisBox a δ,ActualOutgoingFilledSeam x d n)) (q₀:axisBox a δ)
 (q:actual962FullPiece x d n) (matched:q.val=(L q₀).val.2)
 (e:Coord 4≃L[ℝ]E4) (w:CapFilledCarrier x d n):
 e ((outgoing877CoordinateChart x d n hn (outgoing865SameInteriorLift x d n hn L q₀) e).symm w)=
 (actual962Chart x d n hn q).symm w:=by
 rw [←outgoing1007_interior_eq x d n hn a δ L q₀ q matched]
 change e (e.symm ((actual962Chart x d n hn q).symm w))=_
 rw [e.apply_symm_apply]

theorem outgoing1007_reference_coordinate (hn:0<n) (a:axisPlane) (δ:ℝ)
 (L:C(axisBox a δ,ActualOutgoingFilledSeam x d n))
 (emb:IsOpenEmbedding (fun q=>(L q).val.2)) (q₀:axisBox a δ)
 (q:actual962FullPiece x d n) (matched:q.val=(L q₀).val.2)
 (axis:q.val∈range (capBranchInclusion x d n))
 (es:Coord 4≃L[ℝ]Model 4) (et:Coord 4≃L[ℝ]E4):
 et (outgoing884Pair x d n hn a δ L emb q₀ es et (es.symm (originalBoxPos q₀)))=
 (outgoing809SignData x d n S hn q).center:=by
 have pc:=(outgoing884_center x d n hn a δ L emb q₀ es et).2.1
 have read:=outgoing1007_chart_inverse_value x d n hn a δ L q₀ q matched et (L q₀).val.2
 have last:=(outgoing1007_reference_center x d n S hn q axis).2
 exact (congrArg et pc).trans (read.trans ((congrArg (actual962Chart x d n hn q).symm matched.symm).trans last.symm))

theorem outgoing1007_reference_weight (hn:0<n) (a:axisPlane) (δ:ℝ)
 (L:C(axisBox a δ,ActualOutgoingFilledSeam x d n))
 (emb:IsOpenEmbedding (fun q=>(L q).val.2)) (q₀:axisBox a δ)
 (q:actual962FullPiece x d n) (matched:q.val=(L q₀).val.2)
 (axis:q.val∈range (capBranchInclusion x d n))
 (es:Coord 4≃L[ℝ]Model 4) (et:Coord 4≃L[ℝ]E4):
 -(Native911.sc02ChartSign x d n hn (outgoing865SameInteriorLift x d n hn L q₀)
   (et (outgoing884Pair x d n hn a δ L emb q₀ es et (es.symm (originalBoxPos q₀)))))=
 actual950OutgoingWeight x d n hn q (outgoing809SignData x d n S hn q).center:=by
 rw [outgoing1007_reference_coordinate x d n S hn a δ L emb q₀ q matched axis es et,
   ←outgoing1007_interior_eq x d n hn a δ L q₀ q matched]
 rfl
#print axioms outgoing1007_chart_value
#print axioms outgoing1007_reference_coordinate
#print axioms outgoing1007_reference_weight
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1007
