import Actual992C0PositivePartials
import G5R812Real976Axis
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry994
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
theorem actual950_collar_ambient_injective (side:Bool) :
    Injective (originalCollarAmbient x d G side) :=by
 intro b c eq
 apply (actualOriginalSidePoint_isOpenEmbedding x d G side).injective
 exact Subtype.ext eq

theorem actual950_outgoing_center_parameter (p:Completion.Surface d.disk) (a:axisPlane)
 {δ:ℝ} (hd:0<δ) (L:axisBox a δ→ActualOutgoingFilledSeam x d n)
 (post:∀q,originalCollarAmbient x d S.completion true (L q).val.1=
  uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q))
 (b:UnitS3 × capAttachmentTimeOpen x d)
 (point:(S.atlas.charts p).chart.chart a.val=originalCollarAmbient x d S.completion true b):
 (L (actual950AxisCenter a hd)).val.1=b :=by
 apply actual950_collar_ambient_injective x d S.completion true
 rw [post,actual950_axis_center]
 change (S.atlas.charts p).chart.chart (normalUniformizingCoordinates n a.val)=_
 rw [actual950_normal_coordinates_axis n a.val a.property]
 exact point

theorem actual950_incoming_center_parameter (p:Completion.Surface d.disk) (a:axisPlane)
 {δ:ℝ} (hd:0<δ) (L:axisBox a δ→IncomingNativeFilledSeam x d n)
 (post:∀q,originalCollarAmbient x d S.completion false (L q).val.1=
  uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q))
 (b:UnitS3 × capAttachmentTimeOpen x d)
 (point:(S.atlas.charts p).chart.chart a.val=originalCollarAmbient x d S.completion false b):
 (L (actual950AxisCenter a hd)).val.1=b :=by
 apply actual950_collar_ambient_injective x d S.completion false
 rw [post,actual950_axis_center]
 change (S.atlas.charts p).chart.chart (normalUniformizingCoordinates n a.val)=_
 rw [actual950_normal_coordinates_axis n a.val a.property]
 exact point

theorem actual950_inverse_data_axis {M N:Type*} [TopologicalSpace M] [TopologicalSpace N]
 {a:axisPlane} {r δ:ℝ} (hd:δ≤r) (U W:Set M)
 (E:punctBox (a:=a) (R:=r) ≃ₜ U) (F:punctBox (a:=a) (R:=δ) ≃ₜ W)
 (L:axisBox a δ→M) (K:M→N) (div:Set N)
 (inv:Original829InverseData hd U W E F L K div) (q:axisBox a δ):
 K (L q)∈div ↔ q.2.val=0 :=by
 obtain ⟨_,H,read,_,left,_,axis⟩:=inv
 have h:=axis (H q)
 rw [left,read] at h
 exact h.symm
#print axioms actual950_collar_ambient_injective
#print axioms actual950_outgoing_center_parameter
#print axioms actual950_incoming_center_parameter
#print axioms actual950_inverse_data_axis
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry994
