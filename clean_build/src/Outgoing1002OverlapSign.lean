import Outgoing1002ProjectionSign
import Scalar1002ProjectionSign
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
/-- Same-projection derivatives in both genuine physical charts force the calibrated sign. -/
theorem actual950_outgoing_overlap_regular_sign (hn:0<n) (q r:actual962FullPiece x d n)
 (k:Fin n) (u:E4) (hu:u∈(actual950OutgoingOverlap x d n hn q r k).source)
 (off:actual962Chart x d n hn q u∉range (capBranchInclusion x d n))
 (off':actual962Chart x d n hn r (actual950OutgoingOverlap x d n hn q r k u)∉range (capBranchInclusion x d n)) :
 let P:=actual950OutgoingOverlap x d n hn q r k
 0< (-sc02ChartSign x d n hn (actual962Interior x d n hn r) (P u)) *
  (fderiv ℝ P u).det / (-sc02ChartSign x d n hn (actual962Interior x d n hn q) u) :=by
 let P:=actual950OutgoingOverlap x d n hn q r k
 let Ws:=actual950OutgoingPhysicalProjection x d n hn q
 let Wt:=actual950OutgoingPhysicalProjection x d n hn r
 have hs:=actual950_native_projection_regular x d n hn q u hu.1 off
 have ht:=actual950_native_projection_regular x d n hn r (P u) (P.map_source hu).1.1 off'
 have dp:DifferentiableAt ℝ P u:=
  ((actual950_outgoing_overlap_smooth x d n hn q r k).1.contDiffAt
   (P.open_source.mem_nhds hu)).differentiableAt (by simp)
 have germ:(Wt ∘ P)=ᶠ[𝓝 u] Ws:=
  Filter.eventuallyEq_of_mem (P.open_source.mem_nhds hu) (by
   intro z hz
   exact congrArg Subtype.val ((originalFullCapProjection_fiber_iff_orbit x d n hn _ _).mpr
    ⟨k,actual950_outgoing_overlap_readback x d n hn q r k z hz⟩))
 have chain:(fderiv ℝ Wt (P u)).comp (fderiv ℝ P u)=fderiv ℝ Ws u:=
  (fderiv_comp u ht.1 dp).symm.trans germ.fderiv_eq
 have det:=congrArg (fun L:E4→L[ℝ]E4=>L.det) chain
 change LinearMap.det ((fderiv ℝ Wt (P u)).toLinearMap.comp (fderiv ℝ P u).toLinearMap)=_ at det
 rw [LinearMap.det_comp] at det
 exact scalar950_projection_sign hs.2 ht.2 det.symm
#print axioms actual950_outgoing_overlap_regular_sign
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1002
