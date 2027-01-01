import Incoming834FullDistancesV3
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
def Incoming834CompletionReadout (hn:0<n) {a:axisPlane} {δ:ℝ}
    (W:Set (IncomingNativeFilledSeam x d n)) (F:punctBox (a:=a) (R:=δ) ≃ₜ W)
    (L:C(axisBox a δ,IncomingNativeFilledSeam x d n))
    (agree:∀q:punctBox (a:=a) (R:=δ),L (incDiskBox q)=(F q).val):Prop :=
    ∀ (u:ℕ→punctBox (a:=a) (R:=δ)) (q:axisBox a δ),
    Tendsto (fun i=>incDiskBox (u i)) atTop (𝓝 q) →
    let K := fun q=>incoming773LiftPoint x d n (L q)
    let B := range K
    let uq : ℕ→B := fun i=>⟨incoming773LiftPoint x d n (F (u i)).val,
      ⟨incDiskBox (u i),congrArg (incoming773LiftPoint x d n) (agree (u i))⟩⟩
    let bq : B := ⟨K q,⟨q,rfl⟩⟩
    let D := intrinsic805PseudoEMetric 𝓘(ℝ,E4) (incomingGlobalTensor x d S hn) B
    letI : PseudoEMetricSpace B := D
    letI : EDist B := D.toEDist
    letI : UniformSpace B := D.toUniformSpace
    letI : TopologicalSpace B := D.toUniformSpace.toTopologicalSpace
    Tendsto uq atTop (𝓝 bq) ∧
      Tendsto (fun i=>(uq i : UniformSpace.Completion B)) atTop
        (𝓝 (bq : UniformSpace.Completion B))
theorem incoming834_same_815_window (hS:S.GeometryConditions) (hn:0<n)
    (g:∀ _z:CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (β:ℝ) (D2:GG02Data x d n hn S g β) (p:Completion.Surface d.disk) (a:axisPlane)
    (r:ℝ) (U:Set (IncomingNativeFilledSeam x d n)) (E:punctBox (a:=a) (R:=r) ≃ₜ U)
    (H:Incoming815PostedWindow x d n S p a r β U E)
    (HE:∀q,(E q).val.val.2≠0 ∧ origPunctPos q∈OffAxisSource n (S.atlas.charts p).chart ∧ originalCollarAmbient x d S.completion false (E q).val.val.1=uniformizingMap S.completion n (S.atlas.charts p).chart (origPunctPos q))
    (deck:∀q,(E (origPositive n q)).val.val.1=(E q).val.val.1 ∧ (E (origPositive n q)).val.val.2=nativeNormalRotation (deckRoot n) (E q).val.val.2):
    ∃δ:ℝ,0<δ ∧ ∃hd:δ≤r,∃W:Set (IncomingNativeFilledSeam x d n),IsOpen W ∧ W⊆U ∧
    ∃F:punctBox (a:=a) (R:=δ) ≃ₜ W,
    (∀q,(F q).val=(E (signed770_shrink hd q)).val) ∧ (∀q,(F q).val.val.1.2.val<β) ∧
    ∃L:C(axisBox a δ,IncomingNativeFilledSeam x d n),
    IsOpenEmbedding (fun q=>incoming773LiftPoint x d n (L q)) ∧
    ∃agree:∀q:punctBox (a:=a) (R:=δ),L (incDiskBox q)=(F q).val,
    (∀q,originalCollarAmbient x d S.completion false (L q).val.1=uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q)) ∧
    Original829InverseData hd U W E F L (incoming773LiftPoint x d n) incomingCapDivisor ∧
    Incoming829DeckData x d n hn L ∧
    (∀u v:axisBox a δ,ambientIntrinsic 𝓘(ℝ,Model 4) (actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p))
      (range (originalBoxPos (a:=a) (R:=δ))) (originalBoxPos u) (originalBoxPos v)=
      ambientIntrinsic (𝓡 4) (incomingGlobalTensor x d S hn) (range (fun q=>incoming773LiftPoint x d n (L q))) (incoming773LiftPoint x d n (L u)) (incoming773LiftPoint x d n (L v))) ∧
    Incoming834CompletionReadout x d n S hn W F L agree ∧ Native832Readout x d n S p a δ :=by
  obtain ⟨δ,hδ,hd,W,ow,wu,F,ag,act,L,ol,ok,agree,post,axis,ran⟩:=H
  have inv:=incoming829_same_window_inverse_attachment x d n S hn p hd U W wu E F ag act L ⟨ol,ok⟩ agree post axis deck
  have HF:∀q,(F q).val.val.2≠0 ∧ origPunctPos q∈OffAxisSource n (S.atlas.charts p).chart ∧ originalCollarAmbient x d S.completion false (F q).val.val.1=uniformizingMap S.completion n (S.atlas.charts p).chart (origPunctPos q):=by
    intro q
    rw [ag q]
    exact HE (signed770_shrink hd q)
  let B:C(axisBox a δ,incomingCapBall):=⟨fun q=>incoming773LiftPoint x d n (L q),ok.continuous⟩
  refine ⟨δ,hδ,hd,W,ow,wu,F,ag,act,L,ok,agree,post,inv.1,inv.2.2.2.2.2,?_,?_,?_⟩
  · exact incoming834_same_window_full_distances x d n S hS hn g β D2 p a δ W ow F HF act B ok (fun q=>congrArg (incoming773LiftPoint x d n) (agree q)) axis ran
  · exact fun u q lim=>incoming823_full_window_completion x d n S hn hS W F L ok agree u q lim
  · exact native828_interior_inverse_and_representatives x d n S hS p a δ
#print axioms incoming834_same_815_window
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
