import Native790OriginalBoxClosure
import OriginalOutgoingSingleSignedWitnessPass2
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
open Filter Manifold
theorem original794_signed_exact_range (a:axisPlane) (r:ℝ):
    range (origPunctPos (a:=a) (R:=r))=range (originalBoxPos (a:=a) (R:=r)) ∩ {z|normalProjection z≠0}:=by
  ext z
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨⟨incDiskBox q,rfl⟩,fun h=>q.2.property.1 ((join_normproj (q.1.val,q.2.val)).symm.trans h)⟩
  · rintro ⟨⟨q,rfl⟩,hz⟩
    have ne:q.2.val≠0:=by
      intro he
      exact hz ((join_normproj (q.1.val,q.2.val)).trans he)
    exact ⟨(q.1,⟨q.2.val,ne,q.2.property⟩),rfl⟩

def Actual794FixedEndpointRemoval (p:Completion.Surface d.disk) (a:axisPlane) (r:ℝ):Prop:=
  let G:=actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
  let Full:=range (originalBoxPos (a:=a) (R:=r))
  let Punct:=range (origPunctPos (a:=a) (R:=r))
  ∀u v:punctBox (a:=a) (R:=r),
    ambientIntrinsic 𝓘(ℝ,Model 4) G Punct (origPunctPos u) (origPunctPos v)=
      ambientIntrinsic 𝓘(ℝ,Model 4) G Full (origPunctPos u) (origPunctPos v) ∧
    ∀ L,ambientPathLength 𝓘(ℝ,Model 4) G Full (origPunctPos u) (origPunctPos v) L →
       ∃ J:ℕ→ℝ,(∀k,ambientPathLength 𝓘(ℝ,Model 4) G Punct (origPunctPos u) (origPunctPos v) (J k)) ∧ Tendsto J atTop (𝓝 L)

theorem actual794_fixedEndpointRemoval (hS:S.GeometryConditions) (p:Completion.Surface d.disk) (a:axisPlane) (r:ℝ):
    Actual794FixedEndpointRemoval x d n S p a r:=by
  intro u v
  have hu:normalProjection (origPunctPos u)≠0:=fun h=>u.2.property.1 ((join_normproj (u.1.val,u.2.val)).symm.trans h)
  have hv:normalProjection (origPunctPos v)≠0:=fun h=>v.2.property.1 ((join_normproj (v.1.val,v.2.val)).symm.trans h)
  rw [original794_signed_exact_range]
  exact ⟨Native782.native790_actual_box_intrinsic_eq x d S hS p a r _ _ hu hv,
    fun _ path=>Native782.native790_actual_box_sequence x d S hS p a r _ _ hu hv path⟩
#print axioms actual794_fixedEndpointRemoval
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
