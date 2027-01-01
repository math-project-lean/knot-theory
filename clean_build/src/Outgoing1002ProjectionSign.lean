import Outgoing1002Registered
import Outgoing1002SignReadback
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
open Native911
/-- The actual original projection, in the *same* native physical chart. -/
def actual950OutgoingPhysicalProjection (hn:0<n) (q:actual962FullPiece x d n):E4→E4:=
 fun v=>(capBranchedProjection x d n (actual962Chart x d n hn q v)).val

theorem actual950_native_projection_regular (hn:0<n) (q:actual962FullPiece x d n)
 (v:E4) (hv:v∈(actual962Chart x d n hn q).source)
 (off:actual962Chart x d n hn q v∉range (capBranchInclusion x d n)) :
 DifferentiableAt ℝ (actual950OutgoingPhysicalProjection x d n hn q) v ∧
 -sc02ChartSign x d n hn (actual962Interior x d n hn q) v *
  (fderiv ℝ (actual950OutgoingPhysicalProjection x d n hn q) v).det<0 :=by
 let :=capFilledChartedSpace x d n hn
 let r:=actual962Interior x d n hn q
 let e:=original891TargetFrame
 let j:=outgoing877CoordinateChart x d n hn r e
 let W:=actual950OutgoingPhysicalProjection x d n hn q
 have point:j (e.symm v)=actual962Chart x d n hn q v:=by
  change actual962Chart x d n hn q (e (e.symm v))=_
  rw [e.apply_symm_apply]
 have src:e.symm v∈j.source:=by
  refine ⟨trivial,?_⟩
  change e (e.symm v)∈(actual962Chart x d n hn q).source
  rwa [e.apply_symm_apply]
 have no:j (e.symm v)∉range (capBranchInclusion x d n):=point.symm ▸ off
 have wEq:(fun t:E4=>(capBranchedProjection x d n (j (e.symm t))).val)=W:=by
  funext t
  change (capBranchedProjection x d n (actual962Chart x d n hn q (e (e.symm t)))).val=_
  rw [e.apply_symm_apply]
  rfl
 obtain ⟨s,a,_,_,_,_,_,_,_,dw,_⟩:=outgoing914_every_original_regular x d n hn r e (e.symm v) src no
 have sign:=outgoing914_actual_projection_sign x d n hn r e (e.symm v) src no
 rw [wEq,e.apply_symm_apply] at dw sign
 exact ⟨dw,sign⟩
#print axioms actual950_native_projection_regular
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1002
