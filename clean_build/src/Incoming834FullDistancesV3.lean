import Both829ActualConsumers
import Native832Readout
import Incoming823FullWindowCompletion
set_option allowUnsafeReducibility true in
attribute [local reducible] KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.IncomingNativeFilledSeam KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.punctBox KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.axisPlane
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
open SourceActualIncomingGlobalMetric001 SourceActualIncomingMetricRestriction001 SourceActualIncomingNativeCapGauge001
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetric001
open scoped BigOperators
open SourceActualCapNativeCoverTransition SourceFiniteFourier
open SourceUnknotNormalCoordinates SourceCapBranchedTopology SourceNativeDiskPositiveLift
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover
open SourceActualIncomingBallNative001
set_option allowUnsafeReducibility true in
attribute [local reducible] axisBox fullDisk
open Filter
open SourceCapFilledCompact SourceCapFilledHausdorff
theorem incoming834_same_window_full_distances (hS:S.GeometryConditions) (hn:0<n)
    (g:∀ _z:CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (β:ℝ) (D2:GG02Data x d n hn S g β) (p:Completion.Surface d.disk) (a:axisPlane)
    (δ:ℝ) (W:Set (IncomingNativeFilledSeam x d n)) (ow:IsOpen W)
    (F:punctBox (a:=a) (R:=δ) ≃ₜ W)
    (Hδ:∀ q,(F q).val.val.2≠0 ∧ origPunctPos q∈OffAxisSource n (S.atlas.charts p).chart ∧ originalCollarAmbient x d S.completion false (F q).val.val.1=uniformizingMap S.completion n (S.atlas.charts p).chart (origPunctPos q))
    (active:∀q,(F q).val.val.1.2.val<β)
    (B:C(axisBox a δ,incomingCapBall)) (embed:IsOpenEmbedding B)
    (reg:∀q:punctBox (a:=a) (R:=δ),B (incDiskBox q)=incoming773LiftPoint x d n (F q).val)
    (axis:∀q:axisBox a δ,B q∈incomingCapDivisor ↔ q.2.val=0)
    (im:range (fun q:punctBox (a:=a) (R:=δ)=>incoming773LiftPoint x d n (F q).val)=range B \ incomingCapDivisor) :
    ∀u v:axisBox a δ,
      ambientIntrinsic 𝓘(ℝ,Model 4) (actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p))
        (range (originalBoxPos (a:=a) (R:=δ))) (originalBoxPos u) (originalBoxPos v)=
      ambientIntrinsic (𝓡 4) (incomingGlobalTensor x d S hn) (range B) (B u) (B v):=by
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  letI : LocallyCompactSpace incomingCapBall := incomingCapBall.isOpen.locallyCompactSpace
  apply original820_all_full_piece_endpoints x d n S (𝓡 4) hS p a δ B embed (incomingGlobalTensor x d S hn) (incomingGlobalTensor_positive x d S hn) (incomingGlobalTensor_quadratic_smooth x d S hS hn).continuous
  intro u v
  let A: Set (punctBox (a:=a) (R:=δ)) := {q|(F q).val.val.1.2.val<β}
  let K:=fun q:punctBox (a:=a) (R:=δ)=>incoming773LiftPoint x d n (F q).val
  have cost0:=(incoming799_given_E_cost_sets x d n S hn p a δ W ow F β _ (D2.signedLengths.1 p a δ W F Hδ).1 ⟨u,active u⟩ ⟨v,active v⟩).2
  have eqS:range (fun q:A=>origPunctPos q.val)=range (origPunctPos (a:=a) (R:=δ)):=by
    ext z
    exact ⟨fun ⟨q,e⟩=>⟨q.val,e⟩,fun ⟨q,e⟩=>⟨⟨q,active q⟩,e⟩⟩
  have eqT:range (fun q:A=>K q.val)=range K:=by
    ext z
    exact ⟨fun ⟨q,e⟩=>⟨q.val,e⟩,fun ⟨q,e⟩=>⟨⟨q,active q⟩,e⟩⟩
  change ambientIntrinsic _ _ (range (fun q:A=>origPunctPos q.val)) (origPunctPos u) (origPunctPos v)=
    ambientIntrinsic _ _ (range (fun q:A=>K q.val)) (K u) (K v) at cost0
  rw [eqS,eqT] at cost0
  have target:=originalIncoming_anyOpenAxisDistance x d S hS hn (range B) embed.isOpen_range (B (incDiskBox u)) (B (incDiskBox v))
    ⟨_,rfl⟩ ⟨_,rfl⟩ (fun h=>u.2.property.1 ((axis _).mp h)) (fun h=>v.2.property.1 ((axis _).mp h))
  rw [←im,reg u,reg v] at target
  dsimp only
  rw [reg u,reg v]
  exact (D2.removeNormalAxis p a δ u v).1.symm.trans (cost0.trans target)

#print axioms incoming834_same_window_full_distances
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
