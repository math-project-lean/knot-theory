import Incoming999NativeTransportV5
import Native998LocalArrow
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1000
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
open GG02.Reentry999 GG02.Reentry997
theorem incoming1000_native_positive_local (hn:0<n) (β:ℝ)
 (p:Completion.Surface d.disk) (bp:retained949Domain x d n S p)
 (a:axisPlane) (δ:ℝ) (L:C(axisBox a δ,IncomingNativeFilledSeam x d n))
 (emb:IsOpenEmbedding (fun q=>incoming773LiftPoint x d n (L q)))
 (post:∀q,originalCollarAmbient x d S.completion false (L q).val.1=
   uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q))
 (q₀:axisBox a δ) (ws:ℝ) (V:Set (Coord 4)) (oV:IsOpen V)
 (gh:retained950NativeGauge (retained984Weight x d n S p bp.val)=retained950NativeGauge ws)
 (center:incomingCapBall):
 let es:=GG02.original891SourceFrame
 let et:=GG02.original891TargetFrame
 let s:=fun q:axisBox a δ=>es.symm (originalBoxPos q)
 let hs:=es.symm.toHomeomorph.isOpenEmbedding.comp (original786_fullBox_openEmbedding a δ)
 let t:=fun q=>incoming773LiftPoint x d n (L q)
 let j:=incoming872CoordinateChart (t q₀) et
 let P:=coordinate880Partial q₀ s hs t emb j
 let Q:=coordinate990Partial P ws 1 V oV
 let T:=native950FrameConjugate es Q
 (∀v∈V,es v∈uniformizingSource S.completion n (S.atlas.charts p).chart) →
 ContDiffOn ℝ ∞ Q Q.source → ContDiffOn ℝ ∞ Q.symm Q.target →
 (∀u∈Q.source,0<(fderiv ℝ Q u).det) →
 ∃R:OpenPartialHomeomorph (Model 4) (Model 4),
 R.source=T.source∩(retained809NormalizedChart x d n S hn β p bp).domain ∧
 (∀u∈R.source,R u=T u) ∧
 R.source⊆(retained809NormalizedChart x d n S hn β p bp).domain ∧
 R.target⊆(incoming949Chart x d n S hn center).domain ∧
 ContDiffOn ℝ ∞ R R.source ∧ ContDiffOn ℝ ∞ R.symm R.target ∧
 (∀u∈R.source,0<(fderiv ℝ R u).det) ∧
 (∀u∈R.source,(incoming949Chart x d n S hn center).projection (R u)=
   (retained809NormalizedChart x d n S hn β p bp).projection u) :=by
 intro es et s hs t j P Q T safe fw bw pos
 let C:=retained809NormalizedChart x d n S hn β p bp
 let D:=incoming949Chart x d n S hn center
 let U:=T.source∩C.domain
 have ou:IsOpen U:=T.open_source.inter C.domain_open
 have maps:=incoming999_native_intertwining x d n S hn β p bp a δ L emb post q₀ ws V oV gh center safe
 have sm:=native997_conjugate_smooth es Q fw bw
 have positive:=native997_conjugate_positive es Q fw bw pos
 let R:=T.restr U
 have rs:R.source=U:=by
  change T.source∩interior U=U
  rw [ou.interior_eq]
  exact inter_eq_right.mpr inter_subset_left
 have target:R.target⊆D.domain:=by
  intro y hy
  have inside:T.symm y∈U:=interior_subset hy.2
  have h:=(maps (T.symm y) inside.1 inside.2).1
  rwa [T.right_inv hy.1] at h
 have rfw:ContDiffOn ℝ ∞ R R.source:=sm.1.mono (fun _ hx=>hx.1)
 have rbw:ContDiffOn ℝ ∞ R.symm R.target:=sm.2.mono (fun _ hy=>hy.1)
 refine ⟨R,rs,fun _ _=>rfl,?_,target,rfw,rbw,?_,?_⟩
 · rw [rs]
   exact inter_subset_right
 · intro u hu
   exact positive.1 u hu.1
 · intro u hu
   have h: u∈U:=rs ▸ hu
   exact (maps u h.1 h.2).2
#print axioms incoming1000_native_positive_local
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1000
