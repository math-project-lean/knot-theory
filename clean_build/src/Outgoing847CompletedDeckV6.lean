import Outgoing846SameWindowCompletionDeck
import Range847ActionV3
import Completion847FiniteAction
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
theorem outgoing847_same_window_completed_deck (hn:0<n) (k:Circle)
    (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ] E4→L[ℝ]ℝ)
    (σ:Measure (CapFilledCarrier x d n)) (ν:Measure ClosedBall4)
    (W0:TopologicalSpace.Opens (CapFilledCarrier x d n)) (V0:TopologicalSpace.Opens ClosedBall4)
    (phys:ActualOutgoingPhysicalTuple x d n S hn k g σ ν W0 V0)
    (hS:S.GeometryConditions) (p:Completion.Surface d.disk) (a:axisPlane) (δ:ℝ)
    (W:Set (ActualOutgoingFilledSeam x d n)) (F:punctBox (a:=a) (R:=δ) ≃ₜ W)
    (L:C(axisBox a δ,ActualOutgoingFilledSeam x d n))
    (emb:IsOpenEmbedding (fun q=>(L q).val.2))
    (distances:Outgoing833WindowDistances x d n S hn g p a δ W F L emb)
    (deck:Outgoing822DeckData x d n hn L):
    letI:=S.completion.ambientCharts
    letI:=S.completion.ambientManifold
    letI:=capFilledChartedSpace x d n hn
    letI:=capFilledIsManifold x d n hn
    let Gs:=actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
    let f:=originalBoxPos (a:=a) (R:=δ)
    let h:=fun q=>(L q).val.2
    let hf:= (original786_fullBox_openEmbedding a δ).injective
    let hh:=emb.injective
    let eq:=distances.2
    let sep : ∀u v:range f,ambientIntrinsic 𝓘(ℝ,Model 4) Gs (range f) u.val v.val=0→u=v :=
      fun u v hz=>Subtype.ext (native828_relative_separates x d n S hS p (range f) u.val v.val hz)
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
:=by
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  letI:=capFilledChartedSpace x d n hn
  letI:=capFilledIsManifold x d n hn
  let Gs:=actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
  let f:=originalBoxPos (a:=a) (R:=δ)
  let h:=fun q=>(L q).val.2
  let hf:= (original786_fullBox_openEmbedding a δ).injective
  let hh:=emb.injective
  let eq:=distances.2
  let sep : ∀u v:range f,ambientIntrinsic 𝓘(ℝ,Model 4) Gs (range f) u.val v.val=0→u=v :=
    fun u v hz=>Subtype.ext (native828_relative_separates x d n S hS p (range f) u.val v.val hz)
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
  let e:=range837RelativeIsometry 𝓘(ℝ,Model 4) (𝓡∂ 4) Gs g f h hf hh eq sep
  letI:=canonicalCompletedIntrinsicEMetric DA
  letI:=canonicalCompletedIntrinsicEMetric DB
  letI : PseudoEMetricSpace (UniformSpace.Completion (range f)) := (canonicalCompletedIntrinsicEMetric DA).toPseudoEMetricSpace
  letI : PseudoEMetricSpace (UniformSpace.Completion (range h)) := (canonicalCompletedIntrinsicEMetric DB).toPseudoEMetricSpace
  letI : EDist (UniformSpace.Completion (range f)) := (canonicalCompletedIntrinsicEMetric DA).toPseudoEMetricSpace.toEDist
  letI : EDist (UniformSpace.Completion (range h)) := (canonicalCompletedIntrinsicEMetric DB).toPseudoEMetricSpace.toEDist
  let C:=range837CompletionIsometry 𝓘(ℝ,Model 4) (𝓡∂ 4) Gs g f h hf hh eq sep
  let tau : axisBox a δ ≃ axisBox a δ :=
    { toFun:=full779_positive n
      invFun:=(full779_positive n)^[n-1]
      left_inv:=fun q=>(deck.2.2.2.1 q).2
      right_inv:=fun q=>(deck.2.2.2.1 q).1 }
  have dc:= (outgoing846_same_window_completion_and_deck_cost x d n S hn k g σ ν W0 V0 phys hS p a δ W F L emb distances deck).2
  have ct:∀u v:axisBox a δ,edist (⟨h (tau u),⟨tau u,rfl⟩⟩:range h) ⟨h (tau v),⟨tau v,rfl⟩⟩=
      edist (⟨h u,⟨u,rfl⟩⟩:range h) ⟨h v,⟨v,rfl⟩⟩ := by
    intro u v
    exact dc 1 u v
  have cs:∀u v:axisBox a δ,edist (⟨f (tau u),⟨tau u,rfl⟩⟩:range f) ⟨f (tau v),⟨tau v,rfl⟩⟩=
      edist (⟨f u,⟨u,rfl⟩⟩:range f) ⟨f v,⟨v,rfl⟩⟩ := by
    intro u v
    exact (eq (tau u) (tau v)).trans ((ct u v).trans (eq u v).symm)
  let t:=range847Isometry f hf tau cs
  let dd:=range847Isometry h hh tau ct
  have con:∀v:range f,e (t v)=dd (e v):=fun v=>range847_coordinate_conjugacy f h hf hh tau v
  have tp:∀v:range f,t^[n] v=v:=range847_period f hf tau n deck.2.2.1
  have dp:∀v:range h,dd^[n] v=v:=range847_period h hh tau n deck.2.2.1
  have TP:=completion847_period t n tp
  have DP:=completion847_period dd n dp
  have TI:∀z:UniformSpace.Completion (range f),(intrinsic805CompletionEquiv t).symm z=(intrinsic805CompletionEquiv t)^[n-1] z:=homeomorph847_finite_inverse (intrinsic805CompletionEquiv t).toHomeomorph n hn TP
  have DI:∀z:UniformSpace.Completion (range h),(intrinsic805CompletionEquiv dd).symm z=(intrinsic805CompletionEquiv dd)^[n-1] z:=homeomorph847_finite_inverse (intrinsic805CompletionEquiv dd).toHomeomorph n hn DP
  refine ⟨t,dd,fun q=>range847_action_coe f hf tau q,?_,?_⟩
  · rintro ⟨_,⟨q,rfl⟩⟩
    change (range847Action h hh tau ⟨h q,⟨q,rfl⟩⟩).val=_
    rw [range847_action_coe]
    exact deck.1 q 1
  · dsimp only
    have cj:=completion847_all_iterate_conjugacy e t dd con
    refine ⟨cj.1,cj.2,fun z=>⟨TP z,TI z⟩,fun z=>⟨DP z,DI z⟩,?_,?_,?_,?_,?_⟩
    · intro z
      rw [TI,DI]
      exact cj.1 (n-1) z
    · intro z
      rw [DI,TI]
      exact cj.2 (n-1) z
    · intro q
      refine ⟨⟨h ((full779_positive n)^[n-1] q),⟨(full779_positive n)^[n-1] q,rfl⟩⟩,deck.2.2.2.2 q,?_⟩
      rw [DI,completion847_iterate_coe]
      change (((range847Action h hh tau)^[n-1] ⟨h q,⟨q,rfl⟩⟩:range h):UniformSpace.Completion (range h))=_
      rw [range847_iterate_coe]
      rfl
    · intro q j
      rw [completion847_iterate_coe]
      change (((range847Action f hf tau)^[j] ⟨f q,⟨q,rfl⟩⟩:range f):UniformSpace.Completion (range f))=_
      rw [range847_iterate_coe]
      rfl
    · intro q j
      refine ⟨⟨h ((full779_positive n)^[j] q),⟨(full779_positive n)^[j] q,rfl⟩⟩,deck.1 q j,?_⟩
      rw [completion847_iterate_coe]
      change (((range847Action h hh tau)^[j] ⟨h q,⟨q,rfl⟩⟩:range h):UniformSpace.Completion (range h))=_
      rw [range847_iterate_coe]
      rfl

#print axioms outgoing847_same_window_completed_deck
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
