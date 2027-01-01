import Outgoing847CompletedDeckV6
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG03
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
open SourceOpenCollarGluing SourceActualIncomingAttachment001
def Outgoing854CompletedAction (hn:0<n) (g:∀_z:CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ]ℝ)
    (p:Completion.Surface d.disk) (a:axisPlane) (δ:ℝ) (L:C(axisBox a δ,ActualOutgoingFilledSeam x d n)):Prop:=
    letI:=S.completion.ambientCharts
    letI:=S.completion.ambientManifold
    letI:=capFilledChartedSpace x d n hn
    letI:=capFilledIsManifold x d n hn
    let Gs:=actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
    let f:=originalBoxPos (a:=a) (R:=δ)
    let h:=fun q=>(L q).val.2
    ∃ (hf:Injective f) (hh:Injective h)
      (eq:∀u v,ambientIntrinsic 𝓘(ℝ,Model 4) Gs (range f) (f u) (f v)=ambientIntrinsic (𝓡∂ 4) g (range h) (h u) (h v))
      (sep:∀u v:range f,ambientIntrinsic 𝓘(ℝ,Model 4) Gs (range f) u.val v.val=0→u=v),
    let DA:=range837SourceEMetric 𝓘(ℝ,Model 4) Gs f sep
    let DB:=range837TargetEMetric 𝓘(ℝ,Model 4) (𝓡∂ 4) Gs g f h hf hh eq sep
    letI : EMetricSpace (range f):=DA
    letI : EMetricSpace (range h):=DB
    letI : PseudoEMetricSpace (range f):=DA.toPseudoEMetricSpace
    letI : PseudoEMetricSpace (range h):=DB.toPseudoEMetricSpace
    letI : EDist (range f):=DA.toPseudoEMetricSpace.toEDist
    letI : EDist (range h):=DB.toPseudoEMetricSpace.toEDist
    letI : UniformSpace (range f):=DA.toPseudoEMetricSpace.toUniformSpace
    letI : UniformSpace (range h):=DB.toPseudoEMetricSpace.toUniformSpace
    letI:=canonicalCompletedIntrinsicEMetric DA
    letI:=canonicalCompletedIntrinsicEMetric DB
    letI : PseudoEMetricSpace (UniformSpace.Completion (range f)) := (canonicalCompletedIntrinsicEMetric DA).toPseudoEMetricSpace
    letI : PseudoEMetricSpace (UniformSpace.Completion (range h)) := (canonicalCompletedIntrinsicEMetric DB).toPseudoEMetricSpace
    letI : EDist (UniformSpace.Completion (range f)) := (canonicalCompletedIntrinsicEMetric DA).toPseudoEMetricSpace.toEDist
    letI : EDist (UniformSpace.Completion (range h)) := (canonicalCompletedIntrinsicEMetric DB).toPseudoEMetricSpace.toEDist
    let C:=range837CompletionIsometry 𝓘(ℝ,Model 4) (𝓡∂ 4) Gs g f h hf hh eq sep
    (∀q:axisBox a δ,C (⟨f q,⟨q,rfl⟩⟩:range f)=(⟨h q,⟨q,rfl⟩⟩:range h)) ∧
    (∀q:axisBox a δ,C.symm (⟨h q,⟨q,rfl⟩⟩:range h)=(⟨f q,⟨q,rfl⟩⟩:range f)) ∧
    ∃ t:range f ≃ᵢ range f,∃ dd:range h ≃ᵢ range h,
    (∀q:axisBox a δ,t ⟨f q,⟨q,rfl⟩⟩=⟨f (full779_positive n q),⟨full779_positive n q,rfl⟩⟩) ∧
    (∀v:range h,(dd v).val=capFilledPositiveDeck x d n v.val) ∧
    (let T:=intrinsic805CompletionEquiv t
     let D:=intrinsic805CompletionEquiv dd
     (∀(j:ℕ)(z:UniformSpace.Completion (range f)),C (T^[j] z)=D^[j] (C z)) ∧
     (∀(j:ℕ)(z:UniformSpace.Completion (range h)),C.symm (D^[j] z)=T^[j] (C.symm z)) ∧
     (∀z:UniformSpace.Completion (range f),T^[n] z=z ∧ T.symm z=T^[n-1] z) ∧
     (∀z:UniformSpace.Completion (range h),D^[n] z=z ∧ D.symm z=D^[n-1] z) ∧
     (∀z:UniformSpace.Completion (range f),C (T.symm z)=D.symm (C z)) ∧
     (∀z:UniformSpace.Completion (range h),C.symm (D.symm z)=T.symm (C.symm z)) ∧
     (∀q:axisBox a δ,∃v:range h,v.val=(actualFullCapPositiveDeckHomeomorph x d n hn).symm (h q) ∧
       D.symm (⟨h q,⟨q,rfl⟩⟩:range h)=(v:UniformSpace.Completion (range h))) ∧
     (∀q:axisBox a δ,∀j:ℕ,T^[j] (⟨f q,⟨q,rfl⟩⟩:range f)=
       (⟨f ((full779_positive n)^[j] q),⟨(full779_positive n)^[j] q,rfl⟩⟩:range f)) ∧
     (∀q:axisBox a δ,∀j:ℕ,∃v:range h,v.val=(capFilledPositiveDeck x d n)^[j] (h q) ∧
       D^[j] (⟨h q,⟨q,rfl⟩⟩:range h)=(v:UniformSpace.Completion (range h))))
def GG05Outgoing854CompletedOrbitField (hn:0<n) (g:∀_z:CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) (β:ℝ) (p:Completion.Surface d.disk) (a:axisPlane):Prop:=
  letI:=capFilledChartedSpace x d n hn
  letI:=capFilledIsManifold x d n hn
  ∃r:ℝ,0<r ∧ ∃U:Set (ActualOutgoingFilledSeam x d n),IsOpen U ∧ ∃E:punctBox (a:=a) (R:=r) ≃ₜ U,
  ∃δ:ℝ,0<δ ∧ ∃hd:δ≤r,∃W:Set (ActualOutgoingFilledSeam x d n),IsOpen W ∧ W⊆U ∧
  ∃F:punctBox (a:=a) (R:=δ) ≃ₜ W, (∀q,(F q).val=(E (signed770_shrink hd q)).val) ∧
    (∀q,(F q).val.val.1.2.val<β) ∧
  ∃L:C(axisBox a δ,ActualOutgoingFilledSeam x d n),IsOpenEmbedding (fun q=>(L q).val.2) ∧
    (∀q:punctBox (a:=a) (R:=δ),L (incDiskBox q)=(F q).val) ∧
    Original829InverseData hd U W E F L (fun z:ActualOutgoingFilledSeam x d n=>z.val.2) (range (capBranchInclusion x d n)) ∧
    Outgoing854CompletedAction x d n S hn g p a δ L
theorem gg05_854_registered_D3_completed_orbit (hS:S.GeometryConditions) (hn:0<n) (k:Circle)
    (g:∀_z:CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (σ:Measure (CapFilledCarrier x d n)) (ν:Measure ClosedBall4)
    (W0:TopologicalSpace.Opens (CapFilledCarrier x d n)) (V0:TopologicalSpace.Opens ClosedBall4)
    (phys:ActualOutgoingPhysicalTuple x d n S hn k g σ ν W0 V0) (β:ℝ)
    (D3:GG03Data x d n S hn g β) (p:Completion.Surface d.disk) (a:axisPlane)
    (ha:a.val∈(S.atlas.charts p).chart.chart.source) (k0:UnitS3 × capAttachmentTimeOpen x d)
    (at0:(S.atlas.charts p).chart.chart a.val=originalCollarAmbient x d S.completion true k0) (inside:k0.2.val<β):
    GG05Outgoing854CompletedOrbitField x d n S hn g β p a:=by
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  letI:=capFilledChartedSpace x d n hn
  letI:=capFilledIsManifold x d n hn
  obtain ⟨r,hr,U,ou,E,H,_paths,_invpath,_d0,δ,hd,le,W,ow,wu,F,ag,act,L,_ol,op,agree,_post,_sc,_ax,_im,deck,_rep,_src,dist,inv,_att,comp,_uniq⟩:=D3.outgoing p a ha k0 at0 inside
  refine ⟨r,hr,U,ou,E,δ,hd,le,W,ow,wu,F,ag,act,L,op,agree,inv,?_⟩
  obtain ⟨hf,hh,eq,sep,read⟩:=comp
  refine ⟨hf,hh,eq,sep,read.1,read.2.1,?_⟩
  exact outgoing847_same_window_completed_deck x d n S hn k g σ ν W0 V0 phys hS p a δ W F L op dist deck
#print axioms gg05_854_registered_D3_completed_orbit
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
