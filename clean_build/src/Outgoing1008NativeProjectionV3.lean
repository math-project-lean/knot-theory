import Outgoing1008JointGate
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1008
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
open GG02.Reentry996 GG02.Reentry993
open GG02.Reentry999 GG02.Reentry1002 GG02.Reentry1007 GG02.Outgoing809 GG02.OriginalWeight809
theorem outgoing1008_native_intertwining (hn:0<n) (β:ℝ)
 (p:Completion.Surface d.disk) (bp:retained949Domain x d n S p)
 (a:axisPlane) (δ:ℝ) (L:C(axisBox a δ,ActualOutgoingFilledSeam x d n))
 (emb:IsOpenEmbedding (fun q=>(L q).val.2))
 (post:∀q,originalCollarAmbient x d S.completion true (L q).val.1=
   uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q))
 (q₀:axisBox a δ) (ws wt:ℝ) (V:Set (Coord 4)) (oV:IsOpen V)
 (gh:retained950NativeGauge (retained984Weight x d n S p bp.val)=retained950NativeGauge ws)
 (q:actual962FullPiece x d n) (matched:q.val=(L q₀).val.2)
 (weight:wt=actual950OutgoingWeight x d n hn q (outgoing809SignData x d n S hn q).center):
 letI:=capFilledChartedSpace x d n hn
 letI:=capFilledIsManifold x d n hn
 let es:=GG02.original891SourceFrame
 let et:=GG02.original891TargetFrame
 let P:=outgoing884Pair x d n hn a δ L emb q₀ es et
 let _j:=outgoing877CoordinateChart x d n hn (outgoing865SameInteriorLift x d n hn L q₀) et
 let Q:=coordinate990Partial P ws wt V oV
 let T:=native950FrameConjugate es Q
 (∀v∈V,es v∈uniformizingSource S.completion n (S.atlas.charts p).chart) →
 ∀u∈T.source,u∈(retained809NormalizedChart x d n S hn β p bp).domain →
 T u∈(outgoing809NormalizedChart x d n S hn q).domain →
 (outgoing809NormalizedChart x d n S hn q).projection (T u)=
   (retained809NormalizedChart x d n S hn β p bp).projection u :=by
 intro es et P j Q T safe u hu hc ht
 obtain ⟨v,rfl⟩:=es.surjective u
 have hv:v∈Q.source:=by
  have h:=(native950_frame_source es Q (es v)).mp hu
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using h
 obtain ⟨hy,c,hπval,hπ⟩:=outgoing993_normalized_projection x d n S hn p a δ L emb post q₀ ws wt V oV safe v hv
 let rt:=(retained950NativeGauge (actual950OutgoingWeight x d n hn q (outgoing809SignData x d n S hn q).center)).symm (T (es v))
 have rtmem:rt∈(actual966ChartAt x d n S hn q).domain:=ht.1
 have full:=(actual950_family_domain x d n S hn q rt rtmem).2
 have point:actual962Chart x d n hn q rt=j ((axis953Frame wt).symm (Q v)):=by
  change actual962Chart x d n hn q
    ((retained950NativeGauge (actual950OutgoingWeight x d n hn q (outgoing809SignData x d n S hn q).center)).symm
      (T (es v)))=_
  rw [←weight,native950_frame_apply,gauge999_native_symm_apply]
  exact (outgoing1007_chart_value x d n hn a δ L q₀ q matched et ((axis953Frame wt).symm (Q v))).symm
 have cap:actual962PiecePoint x d n q (actual962Chart x d n hn q rt)=c:=by
  apply Subtype.ext
  exact (actual962_piece_point_val x d n q full).trans
   ((congrArg (fun w=>(capBranchedProjection x d n w).val) point).trans hπval)
 obtain ⟨hz,hp,_,_⟩:=retained996_readback x d n S hn β p bp (es v) hc
 have yz:es ((axis953Frame ws).symm v)=
   (retained950NativeGauge (retained984Weight x d n S p bp.val)).symm (es v):=by
  rw [gh]
  exact (gauge999_native_symm_apply ws v).symm
 have eqsub:(⟨(retained950NativeGauge (retained984Weight x d n S p bp.val)).symm (es v),hz⟩:
    retained949Domain x d n S p)=⟨es ((axis953Frame ws).symm v),hy⟩:=Subtype.ext yz.symm
 change (actual966ChartAt x d n S hn q).projection rt=_
 rw [actual950_family_projection]
 change Geometry.GP942.Rescue809.outgoingInclusion x d S.completion (actual962PiecePoint x d n q (actual962Chart x d n hn q rt))=_
 rw [cap]
 exact hπ.symm.trans ((congrArg (retained949Map x d n S p) eqsub).symm.trans hp.symm)
#print axioms outgoing1008_native_intertwining
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1008
