import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
import Incoming815OriginalSupplier
import Incoming799GivenECostSets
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
def Incoming817SameTruePaths (hn:0<n) (p:Completion.Surface d.disk) (a:axisPlane) (β:ℝ) (r : ℝ) (U : Set (IncomingNativeFilledSeam x d n))
      (E : punctBox (a:=a) (R:=r) ≃ₜ U)
      (H : ∀ q,(E q).val.val.2≠0 ∧
      origPunctPos q∈OffAxisSource n (S.atlas.charts p).chart ∧
      originalCollarAmbient x d S.completion false (E q).val.val.1=
        uniformizingMap S.completion n (S.atlas.charts p).chart (origPunctPos q)):Prop :=
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let A := {q | (E q).val.val.1.2.val < β}
    let ret : A → retainedOriginalComplementOpen x d S.completion β := fun q =>
      incoming755_retainedPoint x d S.completion n β (E q.val).val (H q.val).1 q.property
    let up : A → incomingCapBall := fun q=>incoming773LiftPoint x d n (E q.val).val
    incoming787ForwardProperty x d n S hn p β ret up (fun q : A=>origPunctPos q.val) ∧
    ∀ N : ℕ,
    let B : Set U := {v | v.val.val.1.2.val < β}
    let F := restricted755_homeomorph E B
    ∀ ζ : Fin (N+1) → ℝ → B,
    let η := fun i t=>F.symm (ζ i t)
    (∀ i t,t∈Icc (0:ℝ) 1 → ContinuousAt (ζ i) t) →
    (∀ i t,t∈Icc (0:ℝ) 1 →
      ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) 1 (fun s=>incoming773LiftPoint x d n (ζ i s).val.val) t) →
    (∀ i : Fin N,ζ i.castSucc 1=ζ i.succ 0) →
    (∀ i t,up (η i t)=incoming773LiftPoint x d n (ζ i t).val.val) ∧
    incoming787FiniteConclusion x d n S hn p β ret up (fun q : A=>origPunctPos q.val) N η
set_option allowUnsafeReducibility true in
attribute [local reducible] axisBox fullDisk
theorem incoming817_registered_full_piece (hS:S.GeometryConditions) (hn:0<n) (D1:GG01Data x d n hn S)
    (g:∀ _z:CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (β:ℝ) (D2:GG02Data x d n hn S g β) (p:Completion.Surface d.disk) (a:axisPlane)
    (ha:a.val∈(S.atlas.charts p).chart.chart.source) (k0:UnitS3 × capAttachmentTimeOpen x d)
    (at0:(S.atlas.charts p).chart.chart a.val=originalCollarAmbient x d S.completion false k0) (inside:k0.2.val<β):
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  ∃r:ℝ,0<r ∧ ∃U:Set (IncomingNativeFilledSeam x d n),IsOpen U ∧
    ∃E:punctBox (a:=a) (R:=r) ≃ₜ U, ∃H:∀ q,(E q).val.val.2≠0 ∧ origPunctPos q∈OffAxisSource n (S.atlas.charts p).chart ∧ originalCollarAmbient x d S.completion false (E q).val.val.1=uniformizingMap S.completion n (S.atlas.charts p).chart (origPunctPos q),
      Incoming817SameTruePaths x d n S hn p a β r U E H ∧
      (∀q,(E (origPositive n q)).val.val.1=(E q).val.val.1 ∧ (E (origPositive n q)).val.val.2=nativeNormalRotation (deckRoot n) (E q).val.val.2) ∧
      ∃δ:ℝ,0<δ ∧ ∃hδ:δ≤r, ∃Uδ:Set (IncomingNativeFilledSeam x d n),IsOpen Uδ ∧
      ∃F:punctBox (a:=a) (R:=δ) ≃ₜ Uδ, (∀q,(F q).val=(E (signed770_shrink hδ q)).val) ∧
      (∀q,(F q).val.val.1.2.val<β) ∧ ∃B:C(axisBox a δ,incomingCapBall),IsOpenEmbedding B ∧
       (∀q:punctBox (a:=a) (R:=δ),B (incDiskBox q)=incoming773LiftPoint x d n (F q).val) ∧
       (∀q:axisBox a δ,B q∈incomingCapDivisor ↔ q.2.val=0) ∧
       ∀u v:punctBox (a:=a) (R:=δ),
        ambientIntrinsic 𝓘(ℝ,Model 4) (actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p))
          (range (originalBoxPos (a:=a) (R:=δ))) (origPunctPos u) (origPunctPos v)=
        ambientIntrinsic (𝓡 4) (incomingGlobalTensor x d S hn) (range B) (B (incDiskBox u)) (B (incDiskBox v)):=by
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  obtain ⟨r,hr,U,hU,E,H,_,deck,_⟩:=D1.incoming p a ha ⟨k0,at0.symm⟩
  obtain ⟨δ,hd,hδ,Uδ,hUδ,_,F,agree,active,B,embed,reg,axis,im⟩:=
    (incoming815_given_original_E_active_posted_window x d n S hn p a ha k0 at0 β inside r hr U hU E (fun q=>(H q).2.2) deck).2
  have Hδ:∀ q,(F q).val.val.2≠0 ∧ origPunctPos q∈OffAxisSource n (S.atlas.charts p).chart ∧ originalCollarAmbient x d S.completion false (F q).val.val.1=uniformizingMap S.completion n (S.atlas.charts p).chart (origPunctPos q):=by
    intro q
    rw [agree q]
    exact H (signed770_shrink hδ q)
  refine ⟨r,hr,U,hU,E,H,D2.signedLengths.1 p a r U E H,deck,δ,hd,hδ,Uδ,hUδ,F,agree,active,B,embed,reg,axis,?_⟩
  intro u v
  let A: Set (punctBox (a:=a) (R:=δ)) := {q|(F q).val.val.1.2.val<β}
  let K:=fun q:punctBox (a:=a) (R:=δ)=>incoming773LiftPoint x d n (F q).val
  have cost0:=(incoming799_given_E_cost_sets x d n S hn p a δ Uδ hUδ F β _ (D2.signedLengths.1 p a δ Uδ F Hδ).1 ⟨u,active u⟩ ⟨v,active v⟩).2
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
  rw [reg u,reg v]
  exact (D2.removeNormalAxis p a δ u v).1.symm.trans (cost0.trans target)
#print axioms incoming817_registered_full_piece
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
