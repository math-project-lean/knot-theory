import Outgoing1008NativeProjectionV3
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
theorem outgoing1008_native_positive_local (hn:0<n) (β:ℝ)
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
 ContDiffOn ℝ ∞ Q Q.source → ContDiffOn ℝ ∞ Q.symm Q.target →
 (∀u∈Q.source,0<(fderiv ℝ Q u).det) →
 ∃R:OpenPartialHomeomorph (Model 4) (Model 4),
 R.source=T.source∩((retained809NormalizedChart x d n S hn β p bp).domain∩
   T ⁻¹' (outgoing809NormalizedChart x d n S hn q).domain) ∧
 (∀u∈R.source,R u=T u) ∧
 R.source⊆(retained809NormalizedChart x d n S hn β p bp).domain ∧
 R.target⊆(outgoing809NormalizedChart x d n S hn q).domain ∧
 ContDiffOn ℝ ∞ R R.source ∧ ContDiffOn ℝ ∞ R.symm R.target ∧
 (∀u∈R.source,0<(fderiv ℝ R u).det) ∧
 (∀u∈R.source,(outgoing809NormalizedChart x d n S hn q).projection (R u)=
   (retained809NormalizedChart x d n S hn β p bp).projection u) :=by
 intro es et P j Q T safe fw bw pos
 let C:=retained809NormalizedChart x d n S hn β p bp
 let D:=outgoing809NormalizedChart x d n S hn q
 let U:=T.source∩(C.domain∩T ⁻¹' D.domain)
 have ou:IsOpen U:=by
  have h:=T.continuousOn.isOpen_inter_preimage T.open_source D.domain_open
  simpa only [U,inter_assoc,inter_left_comm] using C.domain_open.inter h
 have maps:=outgoing1008_native_intertwining x d n S hn β p bp a δ L emb post q₀ ws wt V oV gh q matched weight safe
 have sm:=GG02.Reentry997.native997_conjugate_smooth es Q fw bw
 have positive:=GG02.Reentry997.native997_conjugate_positive es Q fw bw pos
 let R:=T.restr U
 have rs:R.source=U:=by
  change T.source∩interior U=U
  rw [ou.interior_eq]
  exact inter_eq_right.mpr inter_subset_left
 have target:R.target⊆D.domain:=by
  intro y hy
  have inside:T.symm y∈U:=interior_subset hy.2
  have h:=inside.2.2
  change T (T.symm y)∈D.domain at h
  rwa [T.right_inv hy.1] at h
 have rfw:ContDiffOn ℝ ∞ R R.source:=sm.1.mono (fun _ hx=>hx.1)
 have rbw:ContDiffOn ℝ ∞ R.symm R.target:=sm.2.mono (fun _ hy=>hy.1)
 refine ⟨R,rs,fun _ _=>rfl,?_,target,rfw,rbw,?_,?_⟩
 · intro u hu
   exact (rs ▸ hu).2.1
 · intro u hu
   exact positive.1 u hu.1
 · intro u hu
   have h:u∈U:=rs ▸ hu
   exact maps u h.1 h.2.1 h.2.2
#print axioms outgoing1008_native_positive_local
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1008
