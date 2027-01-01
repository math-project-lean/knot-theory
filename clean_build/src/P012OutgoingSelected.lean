import P012OutgoingMatch

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
set_option linter.style.haveILetI false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry Geometry.GG02 Geometry.GG01 Geometry.GG13 Geometry.GG25Canonical
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledDeckSmooth SourceCapMetricBoundaryCoverage
open SourceFiniteCoverQuotientMeasure SourceCornerChartMeasure SourceCapMatchedCollarMetric
open SourceActualCapQuotientNeighborhood
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover SourceActualTwoCapComplement
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006

open SourceActualIncomingBallNative001 SourceActualIncomingMetricDeck001 SourceActualIncomingGlobalMetric001
open SourceActualIncomingNativeCapGauge001 SourceActualIncomingNativeDeckIsotropy001
open SourceActualIncomingNativeCapDescent001 SourceActualTwoCapPieceDiffeomorph001
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapBranchedTopology SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
open UniformSpace
local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
local instance : MeasurableSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (MeasurableSpace ↥(actualTwoCapComplementOpen x d S.completion))
local instance : BorelSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (BorelSpace ↥(actualTwoCapComplementOpen x d S.completion))
open SourceActualTwoCapDivisor001


open GG01 GG25Canonical GG13 GG13CoverNative ASDNormalConventions

open GC03 GC06
open Geometry.GP01 KnotHolonomy.Geometry Completion
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.FullContracts20261013 ASDGeometry
open Geometry.GG17 Geometry.GG13CoverNative Geometry.GG20 Geometry.GG24
set_option allowUnsafeReducibility true in
attribute [local reducible] IncomingNativeFilledSeam ActualOutgoingFilledSeam
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricRegularity
open SourceActualCapInteriorModel SourceActualCapInteriorMembership
set_option allowUnsafeReducibility true in
attribute [local reducible] punctBox axisPlane axisBox fullDisk
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingAttachment001
open KnotHolonomy.FullContracts20261013.ASDAdjoint KnotHolonomy.FullContracts20261013.ASDSectors
open Geometry.GP01

open Geometry.GG02.Native911
open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
/-- The complete original native packet, with its original charts and all inverse,
tensor, signed-Jacobian, ordinary-germ and axis-deck fields unchanged. -/
def OriginalOutgoing933NativePacket (hn : 0<n)
    (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (p : Completion.Surface d.disk) (a : axisPlane) (δ : ℝ)
    (L : C(axisBox a δ,ActualOutgoingFilledSeam x d n))
    (emb : IsOpenEmbedding (fun q=>(L q).val.2)) : Prop :=
    letI:=S.completion.ambientCharts
    letI:=S.completion.ambientManifold
    letI:=capFilledChartedSpace x d n hn
    letI:=capFilledIsManifold x d n hn
    ∀q₀:axisBox a δ,
    let es:=original891SourceFrame
    let et:=original891TargetFrame
    let E:=outgoing884Pair x d n hn a δ L emb q₀ es et
    let r:=outgoing865SameInteriorLift x d n hn L q₀
    let j:=outgoing877CoordinateChart x d n hn r et
    let B:=range (fun q=>(L q).val.2)
    let source:=fun u v:Coord 4=>(ambientIntrinsic 𝓘(ℝ,Model 4)
       (actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p))
       (range (originalBoxPos (a:=a) (R:=δ))) (es u) (es v)).toReal^2
    let target:=fun u v:Coord 4=>(ambientIntrinsic (𝓡∂4) g B (j u) (j v)).toReal^2
    ∃A:Set (Coord 4),Four890PhysicalCoordinates j (range (capBranchInclusion x d n)) E source target A (es.symm (originalBoxPos q₀)) ∧
    ContMDiffOn 𝓘(ℝ,Model 4) (𝓡∂4) ∞ (native895Forward es E j) (es '' A) ∧
    ContMDiffOn (𝓡∂4) 𝓘(ℝ,Model 4) ∞ (native895Inverse es E j) (j '' (E '' A)) ∧
    IsOpen (es '' A) ∧ IsOpen (j '' (E '' A)) ∧
    LeftInvOn (native895Inverse es E j) (native895Forward es E j) (es '' A) ∧
    RightInvOn (native895Inverse es E j) (native895Forward es E j) (j '' (E '' A)) ∧
    Native900Slots (𝓡∂4) (native895Forward es E j) (native895Inverse es E j) (es '' A) (j '' (E '' A)) ∧
    (let wS:=fun v=>normalAmbientOrientationCoefficient S.completion (S.atlas.charts p).chart (normalUniformizingCoordinates n (es v))
     let wT:=fun v=> -(sc02ChartSign x d n hn r (et v))
     ContinuousOn (calibrated904 E wS wT) A ∧ ∀v∈A,0<calibrated904 E wS wT v ∧
       calibrated904 E.symm wT wS (E v)=(calibrated904 E wS wT v)⁻¹ ∧ 0<calibrated904 E.symm wT wS (E v)) ∧
    (∃k:Model 4→UnitS3 × capAttachmentTimeOpen x d,
     (∀q:axisBox a δ,k (originalBoxPos q)=(L q).val.1) ∧
     ((fun y=>(capBranchedProjection x d n y).val) ∘ native895Forward es E j) =ᶠ[𝓝 (originalBoxPos q₀)] ((fun b=>(capAttachmentCapPoint x d b).val) ∘ k) ∧
     (originalCollarAmbient x d S.completion true ∘ k) =ᶠ[𝓝 (originalBoxPos q₀)] uniformizingMap S.completion n (S.atlas.charts p).chart ∧
     (originalBoxPos q₀∈OffAxisSource (G:=S.completion) n (S.atlas.charts p).chart →
        ContMDiffAt 𝓘(ℝ,Model 4) ambientEndModel ∞ k (originalBoxPos q₀))) ∧
    (q₀.2.val=0 →
     ∃A':Set (Coord 4),IsOpen A' ∧ es.symm (originalBoxPos q₀)∈A' ∧ A'⊆A ∧
     ∀v∈A',(capFilledPositiveDeck x d n) (native895Forward es E j (es v))∈j '' (E '' A) ∧
       Deck898Germ (𝓡∂4) (native895Forward es E j) (native895Inverse es E j) (capFilledPositiveDeck x d n) (es v))


/-- The complete original punctured-prefix certificate, tied to the already
selected full map L. Its existential shape avoids expensive data projections;
none of the old inverse, restriction or below-width assertions is dropped. -/
def OriginalOutgoing933Prefix (β : ℝ) (a : axisPlane) (δ : ℝ)
    (L : C(axisBox a δ,ActualOutgoingFilledSeam x d n)) : Prop :=
  ∃ R : ℝ,0<R ∧ ∃ U : Set (ActualOutgoingFilledSeam x d n),IsOpen U ∧
  ∃ E₀ : punctBox (a:=a) (R:=R) ≃ₜ U,∃ le : δ≤R,
  ∃ W : Set (ActualOutgoingFilledSeam x d n),IsOpen W ∧ W⊆U ∧
  ∃ F : punctBox (a:=a) (R:=δ) ≃ₜ W,
    (∀ q,(F q).val=(E₀ (signed770_shrink le q)).val) ∧
    (∀ q,(F q).val.val.1.2.val<β) ∧
    (∀ q : punctBox (a:=a) (R:=δ),L (incDiskBox q)=(F q).val) ∧
    Original829InverseData le U W E₀ F L
      (fun z : ActualOutgoingFilledSeam x d n=>z.val.2) (range (capBranchInclusion x d n))


def OriginalOutgoing933Certificate (hn : 0<n)
    (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (β : ℝ) (p : Completion.Surface d.disk) (a : axisPlane) (radius : ℝ)
    (L : C(axisBox a radius,ActualOutgoingFilledSeam x d n))
    (embedding : IsOpenEmbedding (fun q=>(L q).val.2)) : Prop :=
  (0<radius) ∧
  (∀ q,originalCollarAmbient x d S.completion true (L q).val.1=
    uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q)) ∧
  Outgoing822DeckData x d n hn L ∧
  (∀ q : axisBox a radius,
    originalBoxPos q∈uniformizingSource S.completion n (S.atlas.charts p).chart) ∧
  OriginalOutgoing933NativePacket x d n S hn g p a radius L embedding ∧
  OriginalOutgoing933Prefix x d n β a radius L


section
attribute [local irreducible] OriginalOutgoing933Certificate
structure OriginalOutgoing933Window (hn : 0<n)
    (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (β : ℝ) (p : Completion.Surface d.disk) (a : axisPlane) where
  radius : ℝ
  L : C(axisBox a radius,ActualOutgoingFilledSeam x d n)
  embedding : IsOpenEmbedding (fun q=>(L q).val.2)
  certificate : OriginalOutgoing933Certificate x d n S hn g β p a radius L embedding
end


namespace OriginalOutgoing933Window
variable {x d n S} {hn : 0<n}
    {g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ}
    {β : ℝ} {p : Completion.Surface d.disk} {a : axisPlane}
    (N : OriginalOutgoing933Window x d n S hn g β p a)
theorem positive : 0<N.radius := N.certificate.1
theorem post (q : axisBox a N.radius) :
    originalCollarAmbient x d S.completion true (N.L q).val.1=
      uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q) :=
  N.certificate.2.1 q
theorem deck : Outgoing822DeckData x d n hn N.L := N.certificate.2.2.1
theorem source (q : axisBox a N.radius) :
    originalBoxPos q∈uniformizingSource S.completion n (S.atlas.charts p).chart :=
  N.certificate.2.2.2.1 q
theorem nativePacket : OriginalOutgoing933NativePacket x d n S hn g p a N.radius N.L N.embedding :=
  N.certificate.2.2.2.2.1
theorem originalPrefix : OriginalOutgoing933Prefix x d n β a N.radius N.L :=
  N.certificate.2.2.2.2.2
end OriginalOutgoing933Window

/-- The selected record retains the entire original Outgoing933 specification,
including all original witnesses, inverse fields and the complete native tail. -/
theorem OriginalOutgoing933Window.originalSpec (hn : 0<n)
    (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (β : ℝ) (p : Completion.Surface d.disk) (a : axisPlane)
    (N : OriginalOutgoing933Window x d n S hn g β p a) :
    Outgoing933SignedNativeWindow x d n S hn g β p a := by
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  letI:=capFilledChartedSpace x d n hn
  letI:=capFilledIsManifold x d n hn
  obtain ⟨R,hR,U,ou,E₀,le,W,ow,wu,F,ag,act,agree,inv⟩ := N.originalPrefix
  exact ⟨R,hR,U,ou,E₀,N.radius,N.positive,le,W,ow,wu,F,ag,act,
    N.L,N.embedding,agree,N.post,inv,N.deck,N.source,N.nativePacket⟩

/-- The actual supplier is eliminated exactly once, preserving its selected L
and its complete native packet together. -/
theorem originalOutgoingWindow_ofActualD5 (hn : 0<n)
    (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (β : ℝ) (D5 : GG05Data x d n S hn g β)
    (p : Completion.Surface d.disk) (a : axisPlane)
    (ha : a.val∈(S.atlas.charts p).chart.chart.source)
    (b : UnitS3 × capAttachmentTimeOpen x d)
    (hb : (S.atlas.charts p).chart.chart a.val=originalCollarAmbient x d S.completion true b)
    (below : b.2.val<β) : Nonempty (OriginalOutgoing933Window x d n S hn g β p a) := by
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  letI:=capFilledChartedSpace x d n hn
  letI:=capFilledIsManifold x d n hn
  obtain ⟨R,hR,U,ou,E₀,δ,hd,le,W,ow,wu,F,ag,act,L,op,agree,post,inv,dd,sc,packet⟩ :=
    D5.outgoing p a ha b hb below
  exact ⟨⟨δ,L,op,⟨hd,post,dd,sc,packet,⟨R,hR,U,ou,E₀,le,W,ow,wu,F,ag,act,agree,inv⟩⟩⟩⟩

open Geometry.GG26CanonicalFibre
variable [NeZero n] (hS : S.GeometryConditions) (hAb : AbelianBoundary S)
  (hPositive : PositiveNormalConvention S) (anchor : Circle) (D20 : GG20Data x d S anchor)

/-- The original selected native witness and its comparison with the fixed GG25
frame are one object. Every native packet uses window.L; every frame and action
uses the previously fixed T.A and actual GG26Data.ofActual. -/
structure SelectedOutgoingGG25Match
    (T : TruePhysicalFrameChart x d S hS hAb anchor)
    (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) (β : ℝ) where
  window : OriginalOutgoing933Window x d n S (NeZero.pos n) g β T.p T.a
  radius : ℝ
  positive : 0<radius
  leFrame : radius≤T.A.r
  leWindow : radius≤window.radius
  residue : ℕ
  residue_lt : residue<n
  fullMatch : ∀ q : axisBox T.a radius,
    (actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n))^[residue]
      (T.X.F (boxIncl (leFrame.trans T.A.le) q))=window.L (boxIncl leWindow q)
  rotationMatch : ∀ q : axisBox T.a radius,
    T.X.F (boxIncl (leFrame.trans T.A.le)
      ((physicalFullPositive n (NeZero.pos n))^[residue] q))=window.L (boxIncl leWindow q)
  everyClock : ∀ (j : ℕ) (q : axisBox T.a radius),
    window.L (boxIncl leWindow ((physicalFullPositive n (NeZero.pos n))^[j] q))=
      (actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n))^[j]
        (window.L (boxIncl leWindow q))
  sameSeedAction : ∀ (q : axisBox T.a radius) (v : V S hS hAb anchor),
    GG26.originalFiniteIsometry S.bundle (S.atlas.charts T.p) (residue:ZMod n)
      (fullRealPostingFrame x d S hS hAb anchor T.A (boxIncl leFrame q) v)=
    fullRealPostingFrame x d S hS hAb anchor T.A
      ((physicalFullPositive n (NeZero.pos n))^[residue] (boxIncl leFrame q))
      (Additive.toMul ((GG26Data.ofActual x d S hS hAb hPositive anchor D20).action (residue:ZMod n)) v)

/-- Actual one-witness producer: construct the native record once, compare its
same L with the fixed GG25 posting, and retain the same actual signed action. -/
theorem selectedOutgoingGG25Match_ofActual
    (T : TruePhysicalFrameChart x d S hS hAb anchor)
    (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (β : ℝ) (D5 : GG05Data x d n S (NeZero.pos n) g β)
    (ha : T.a.val∈(S.atlas.charts T.p).chart.chart.source)
    (b : UnitS3 × capAttachmentTimeOpen x d)
    (hb : (S.atlas.charts T.p).chart.chart T.a.val=originalCollarAmbient x d S.completion true b)
    (below : b.2.val<β) :
    Nonempty (SelectedOutgoingGG25Match x d n S hS hAb hPositive anchor D20 T g β) := by
  obtain ⟨W⟩ := originalOutgoingWindow_ofActualD5 x d n S (NeZero.pos n) g β D5 T.p T.a ha b hb below
  let r := min T.A.r W.radius
  have hr : 0<r := lt_min T.A.hr W.positive
  have leA : r≤T.A.r := min_le_left _ _
  have leL : r≤W.radius := min_le_right _ _
  obtain ⟨k,kn,eq,rotation,clock⟩ :=
    fixed_full_posting_matches_supplied_original_window x d S T.p T.a T.X W.L W.post hr
      (leA.trans T.A.le) leL
  exact ⟨⟨W,r,hr,leA,leL,k,kn,eq,rotation,clock,
    fun q v=>(GG26Data.ofActual x d S hS hAb hPositive anchor D20).transported_full_chart T k (boxIncl leA q) v⟩⟩

def select_actual_outgoing_once
    (T : TruePhysicalFrameChart x d S hS hAb anchor)
    (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (β : ℝ) (D5 : GG05Data x d n S (NeZero.pos n) g β)
    (ha : T.a.val∈(S.atlas.charts T.p).chart.chart.source)
    (b : UnitS3 × capAttachmentTimeOpen x d)
    (hb : (S.atlas.charts T.p).chart.chart T.a.val=originalCollarAmbient x d S.completion true b)
    (below : b.2.val<β) :
    SelectedOutgoingGG25Match x d n S hS hAb hPositive anchor D20 T g β :=
  Classical.choice (selectedOutgoingGG25Match_ofActual x d n S hS hAb hPositive anchor D20 T g β D5 ha b hb below)

#print axioms OriginalOutgoing933Window.originalSpec
#print axioms originalOutgoingWindow_ofActualD5
#print axioms selectedOutgoingGG25Match_ofActual
#print axioms select_actual_outgoing_once
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original
