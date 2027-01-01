import Gate886
set_option allowUnsafeReducibility true in
attribute [local reducible] KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.ActualOutgoingFilledSeam KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.punctBox KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.axisPlane
set_option warn.classDefReducibility false in
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.incomingNativeSeamTopology
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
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



open GC03 GC06

theorem outgoing886_ofReal_actual_distance (hn:0<n) (r:capInteriorOpen x d n hn)
 (e:Coord 4≃L[ℝ]E4) :
 letI:=capFilledChartedSpace x d n hn
 ∀ (g:∀q:CapFilledCarrier x d n,TangentSpace (𝓡∂4) q→L[ℝ] TangentSpace (𝓡∂4) q→L[ℝ]ℝ)
 (B:Set (CapFilledCarrier x d n)) (a b:Coord 4),
 a∈outgoing877ChartWindow x d n hn r e B→b∈outgoing877ChartWindow x d n hn r e B→
 (∃l,ambientPathLength (𝓡∂4) g (range (outgoing870Coordinate x d n hn r) ∩ B)
   (outgoing877CoordinateChart x d n hn r e a) (outgoing877CoordinateChart x d n hn r e b) l)→
 ENNReal.ofReal (intrinsicBoxDistance
   (fun y=>tensorMatrix (chart872Tensor (𝓡∂4) g (outgoing877CoordinateChart x d n hn r e) y))
   (outgoing877ChartWindow x d n hn r e B) a b)=
 ambientIntrinsic (𝓡∂4) g (range (outgoing870Coordinate x d n hn r) ∩ B)
   (outgoing877CoordinateChart x d n hn r e a) (outgoing877CoordinateChart x d n hn r e b) :=by
 letI:=capFilledChartedSpace x d n hn
 intro g B a b ha hb ne
 have iff (l:ℝ):PiecewiseLength
   (fun y=>tensorMatrix (chart872Tensor (𝓡∂4) g (outgoing877CoordinateChart x d n hn r e) y))
   (outgoing877ChartWindow x d n hn r e B) a b l ↔
   ambientPathLength (𝓡∂4) g (range (outgoing870Coordinate x d n hn r) ∩ B)
     (outgoing877CoordinateChart x d n hn r e a) (outgoing877CoordinateChart x d n hn r e b) l:=
   piecewise_iff_unit866.trans (outgoing877_same_window_costs x d n hn r e g B a b ha hb l)
 exact inf878_ofReal_transfer _ _ iff ⟨ne.choose,(iff ne.choose).2 ne.choose_spec⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
