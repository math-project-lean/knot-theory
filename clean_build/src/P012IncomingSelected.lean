/- P012 fixed-radius/fixed-L replay against the hash-locked current GG05 inputs. Old C0 resynthesis wrappers and unused unavailable imports are omitted. -/
import P012IncomingReplay.GG31SignedNativeReadbackChartPacket

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812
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
local instance p012CompactIncomingSelection_local_1 : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance p012CompactIncomingSelection_local_2 : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapBranchedTopology SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
open UniformSpace
local instance p012CompactIncomingSelection_local_3 (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
local instance p012CompactIncomingSelection_local_4 : MeasurableSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (MeasurableSpace ↥(actualTwoCapComplementOpen x d S.completion))
local instance p012CompactIncomingSelection_local_5 : BorelSpace (ActualTwoCapComplement x d S.completion) :=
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



set_option linter.defProp false
/-- The complete original incoming native chart tail, factored from
Incoming933AtSourceWindow so the selected delta/L are explicit data indices. -/
def P012OriginalIncomingNativePacket (hn : 0 < n)
    (p : Completion.Surface d.disk) (a : axisPlane) (δ : ℝ)
    (L : C(axisBox a δ, IncomingNativeFilledSeam x d n))
    (op : IsOpenEmbedding (fun q => incoming773LiftPoint x d n (L q))) : Prop :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  ∀q₀:axisBox a δ,
  let es:=original891SourceFrame
  let et:=original891TargetFrame
  let s := fun q : axisBox a δ => es.symm (originalBoxPos q)
  let hs:=es.symm.toHomeomorph.isOpenEmbedding.comp (original786_fullBox_openEmbedding a δ)
  let t:=fun q=>incoming773LiftPoint x d n (L q)
  let j:=incoming872CoordinateChart (t q₀) et
  let E:=coordinate880Partial q₀ s hs t op j
  let source := fun u v:Coord 4 => (ambientIntrinsic 𝓘(ℝ,Model 4)
    (actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p))
    (range (originalBoxPos (a:=a) (R:=δ))) (es u) (es v)).toReal^2
  let target:=fun u v:Coord 4=>(ambientIntrinsic 𝓘(ℝ,KnotHolonomy.Dots.SharedGeometry.E4) (incomingGlobalTensor x d S hn) (range t) (j u) (j v)).toReal^2
  ∃A:Set (Coord 4),Four890PhysicalCoordinates j incomingCapDivisor E source target A (s q₀) ∧
    ContMDiffOn 𝓘(ℝ,Model 4) 𝓘(ℝ,KnotHolonomy.Dots.SharedGeometry.E4) ∞ (native895Forward es E j) (es '' A) ∧
    ContMDiffOn 𝓘(ℝ,KnotHolonomy.Dots.SharedGeometry.E4) 𝓘(ℝ,Model 4) ∞ (native895Inverse es E j) (j '' (E '' A)) ∧
    IsOpen (es '' A) ∧ IsOpen (j '' (E '' A)) ∧
    LeftInvOn (native895Inverse es E j) (native895Forward es E j) (es '' A) ∧
    RightInvOn (native895Inverse es E j) (native895Forward es E j) (j '' (E '' A)) ∧
    Native900Slots 𝓘(ℝ,KnotHolonomy.Dots.SharedGeometry.E4) (native895Forward es E j) (native895Inverse es E j) (es '' A) (j '' (E '' A)) ∧
    (let wS:=fun v=>normalAmbientOrientationCoefficient S.completion (S.atlas.charts p).chart (normalUniformizingCoordinates n (es v))
     let B:=A ∩ es ⁻¹' uniformizingSource S.completion n (S.atlas.charts p).chart
     IsOpen B ∧ (originalBoxPos q₀∈uniformizingSource S.completion n (S.atlas.charts p).chart → s q₀∈B) ∧
     ContinuousOn (calibrated904 E wS (fun _=>1)) B ∧ ∀v∈B,0<calibrated904 E wS (fun _=>1) v ∧
       calibrated904 E.symm (fun _=>1) wS (E v)=(calibrated904 E wS (fun _=>1) v)⁻¹ ∧
       0<calibrated904 E.symm (fun _=>1) wS (E v)) ∧
    (∃k:Model 4→UnitS3 × capAttachmentTimeOpen x d,
     (∀q:axisBox a δ,k (originalBoxPos q)=(L q).val.1) ∧
     ((fun y=>(incomingNativeBallMap n y).val) ∘ native895Forward es E j) =ᶠ[𝓝 (originalBoxPos q₀)] ((fun b=>(incomingAttachmentCapPoint x d b).val) ∘ k) ∧
     (originalCollarAmbient x d S.completion false ∘ k) =ᶠ[𝓝 (originalBoxPos q₀)] uniformizingMap S.completion n (S.atlas.charts p).chart ∧
     (originalBoxPos q₀∈OffAxisSource (G:=S.completion) n (S.atlas.charts p).chart →
        ContMDiffAt 𝓘(ℝ,Model 4) ambientEndModel ∞ k (originalBoxPos q₀))) ∧
    (q₀.2.val=0 →
     ∃A':Set (Coord 4),IsOpen A' ∧ s q₀∈A' ∧ A'⊆A ∧
     ∀v∈A',(incomingMetricDeck n 1) (native895Forward es E j (es v))∈j '' (E '' A) ∧
       Deck898Germ 𝓘(ℝ,KnotHolonomy.Dots.SharedGeometry.E4) (native895Forward es E j) (native895Inverse es E j) (incomingMetricDeck n 1) (es v))

/-- All original prefix, inverse, restriction and clock statements, tied to
this same full L. The original native inverse itself remains in the tail. -/
def P012OriginalIncomingPrefix (β : ℝ) (a : axisPlane) (δ : ℝ)
    (L : C(axisBox a δ, IncomingNativeFilledSeam x d n)) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∃ U : Set (IncomingNativeFilledSeam x d n), IsOpen U ∧
  ∃ E₀ : punctBox (a:=a) (R:=R) ≃ₜ U, ∃ le : δ ≤ R,
  ∃ W : Set (IncomingNativeFilledSeam x d n), IsOpen W ∧ W ⊆ U ∧
  ∃ F : punctBox (a:=a) (R:=δ) ≃ₜ W,
    (∀ q, (F q).val = (E₀ (signed770_shrink le q)).val) ∧
    (∀ q, (F q).val.val.1.2.val < β) ∧
    (∀ q : punctBox (a:=a) (R:=δ), L (incDiskBox q) = (F q).val) ∧
    Original829InverseData le U W E₀ F L (incoming773LiftPoint x d n) incomingCapDivisor

def P012OriginalIncomingCertificate (hn : 0 < n) (β : ℝ)
    (p : Completion.Surface d.disk) (a : axisPlane) (δ : ℝ)
    (L : C(axisBox a δ, IncomingNativeFilledSeam x d n))
    (op : IsOpenEmbedding (fun q => incoming773LiftPoint x d n (L q)))
    (ρ : ℝ) (hρδ : ρ ≤ δ) : Prop :=
  (0 < δ) ∧
  (∀ q, originalCollarAmbient x d S.completion false (L q).val.1 =
    uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q)) ∧
  Incoming829DeckData x d n hn L ∧
  (0 < ρ) ∧
  (∀ q : axisBox a ρ, originalBoxPos (full778_shrink hρδ q) ∈
    uniformizingSource S.completion n (S.atlas.charts p).chart) ∧
  P012OriginalIncomingNativePacket x d n S hn p a δ L op ∧
  P012OriginalIncomingPrefix x d n β a δ L

variable {n}
section
attribute [local irreducible] P012OriginalIncomingCertificate
/-- The original selected full incoming lift and the complete raw native
packet are one object, chosen once before the late reduction input. -/
structure P012IncomingSelection (p : Completion.Surface d.disk) (a : axisPlane) where
  positiveN : 0 < n
  clockBound : ℝ
  radius : ℝ
  L : C(axisBox a radius, IncomingNativeFilledSeam x d n)
  embedding : IsOpenEmbedding (fun q => incoming773LiftPoint x d n (L q))
  sourceRadius : ℝ
  sourceLe : sourceRadius ≤ radius
  full : P012OriginalIncomingCertificate x d n S positiveN clockBound p a radius L embedding
    sourceRadius sourceLe
end

namespace P012IncomingSelection
variable {x d S} {p : Completion.Surface d.disk} {a : axisPlane}
  (N : P012IncomingSelection x d S p a)

theorem positive : 0 < N.radius := N.full.1
theorem post (q : axisBox a N.radius) :
    originalCollarAmbient x d S.completion false (N.L q).val.1 =
      uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q) := N.full.2.1 q
theorem deck : Incoming829DeckData x d n N.positiveN N.L := N.full.2.2.1
theorem sourcePositive : 0 < N.sourceRadius := N.full.2.2.2.1
theorem source (q : axisBox a N.sourceRadius) :
    originalBoxPos (full778_shrink N.sourceLe q) ∈
      uniformizingSource S.completion n (S.atlas.charts p).chart := N.full.2.2.2.2.1 q
theorem nativePacket :
    P012OriginalIncomingNativePacket x d n S N.positiveN p a N.radius N.L N.embedding :=
  N.full.2.2.2.2.2.1
theorem originalPrefix : P012OriginalIncomingPrefix x d n N.clockBound a N.radius N.L :=
  N.full.2.2.2.2.2.2

/-- Every original incoming clause is recovered with this same delta/L. -/
theorem originalSpec : Incoming933SignedNativeWindow x d n S N.positiveN N.clockBound p a := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  obtain ⟨R,hR,U,hU,E₀,le,W,hW,hWU,F,ag,time,agree,inv⟩ := N.originalPrefix
  exact ⟨R,hR,U,hU,E₀,N.radius,N.positive,le,W,hW,hWU,F,ag,time,N.L,N.embedding,
    agree,N.post,inv,N.deck,N.sourceRadius,N.sourcePositive,N.sourceLe,N.source,N.nativePacket⟩

/-- Project only for the frame proof; the full original inverse and all slots
remain available on this same selection through `nativePacket` and `originalPrefix`. -/
theorem certificate :
    OriginalGG07IncomingNativeReadbackWithD5DeckChartPacket x d n S p a N.radius N.L := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  refine ⟨N.positive, ⟨N.positiveN,N.deck⟩,N.embedding,N.post,
    N.sourceRadius,N.sourcePositive,N.sourceLe,N.source,?_⟩
  intro q₀
  let es := original891SourceFrame
  let et := original891TargetFrame
  let s := fun q : axisBox a N.radius => es.symm (originalBoxPos q)
  let hs := es.symm.toHomeomorph.isOpenEmbedding.comp (original786_fullBox_openEmbedding a N.radius)
  let t := fun q : axisBox a N.radius => incoming773LiftPoint x d n (N.L q)
  let J := incoming863InverseChart (t q₀)
  let j := incoming872CoordinateChart (t q₀) et
  let E := Geometry.GG02.coordinate880Partial q₀ s hs t N.embedding j
  have hJtarget : J.target = Set.univ :=
    (incoming863_chart_geometry (t q₀)).2.1
  have htarget (q : axisBox a N.radius) : t q ∈ j.target := by
    change t q ∈ J.target ∧ J.symm (t q) ∈
      et.toHomeomorph.toOpenPartialHomeomorph.target
    constructor
    · rw [hJtarget]
      trivial
    · exact Set.mem_univ _
  obtain ⟨A,hFour,hF,_hInv,hOpenV,_hOpenT,_hLeft,_hRight,_hSlots,_hOrient,clock,_hAxis⟩ :=
    N.nativePacket q₀
  have hCenter : s q₀ ∈ A := hFour.2.1
  have hmem : originalBoxPos q₀ ∈ es '' A := ⟨s q₀,hCenter,es.apply_symm_apply _⟩
  refine ⟨es '' A,hOpenV,hmem,native895Forward es E j,hF,?_,clock⟩
  intro q
  have hEq : E (s q) = j.symm (t q) :=
    (Geometry.GG02.coordinate880_forward_readback q₀ s hs t N.embedding j q (htarget q)).2.1
  change j (E (s q)) = t q
  rw [hEq,j.right_inv (htarget q)]


/-- Exactly one use of the original same-D5 incoming supplier, with no late hR. -/
private def ofD5WithClockBound (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    {n : ℕ} (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n)
    (g : ∀ _z : CapFilledCarrier x d n, KnotHolonomy.Dots.SharedGeometry.E4 →L[ℝ] KnotHolonomy.Dots.SharedGeometry.E4 →L[ℝ] ℝ)
    (β : ℝ) (D5 : GG05Data x d n S hn g β)
    (p : Completion.Surface d.disk) (a : axisPlane)
    (ha : a.val ∈ (S.atlas.charts p).chart.chart.source)
    (b : UnitS3 × capAttachmentTimeOpen x d)
    (hb : (S.atlas.charts p).chart.chart a.val = originalCollarAmbient x d S.completion false b)
    (ins : b.2.val < β) : {N : P012IncomingSelection x d S p a // N.clockBound = β} :=
  Classical.choice (by
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    obtain ⟨R,hR,U,hU,E₀,δ,hδ,le,W,hW,hWU,F,ag,time,L,op,agree,post,inv,deck,
        ρ,hρ,hρδ,support,packet⟩ := D5.incoming p a ha b hb ins
    exact ⟨⟨⟨hn,β,δ,L,op,ρ,hρδ,
      ⟨hδ,post,deck,hρ,support,packet,⟨R,hR,U,hU,E₀,le,W,hW,hWU,F,ag,time,agree,inv⟩⟩⟩,rfl⟩⟩)


/-- The bounded original selection, retaining the literal incoming beta. -/
def ofD5 (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    {n : ℕ} (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n)
    (g : ∀ _z : CapFilledCarrier x d n, KnotHolonomy.Dots.SharedGeometry.E4 →L[ℝ] KnotHolonomy.Dots.SharedGeometry.E4 →L[ℝ] ℝ)
    (β : ℝ) (D5 : GG05Data x d n S hn g β)
    (p : Completion.Surface d.disk) (a : axisPlane)
    (ha : a.val ∈ (S.atlas.charts p).chart.chart.source)
    (b : UnitS3 × capAttachmentTimeOpen x d)
    (hb : (S.atlas.charts p).chart.chart a.val = originalCollarAmbient x d S.completion false b)
    (ins : b.2.val < β) : P012IncomingSelection x d S p a :=
  (ofD5WithClockBound x d S hn g β D5 p a ha b hb ins).val

theorem ofD5_clockBound (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    {n : ℕ} (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n)
    (g : ∀ _z : CapFilledCarrier x d n, KnotHolonomy.Dots.SharedGeometry.E4 →L[ℝ] KnotHolonomy.Dots.SharedGeometry.E4 →L[ℝ] ℝ)
    (β : ℝ) (D5 : GG05Data x d n S hn g β)
    (p : Completion.Surface d.disk) (a : axisPlane)
    (ha : a.val ∈ (S.atlas.charts p).chart.chart.source)
    (b : UnitS3 × capAttachmentTimeOpen x d)
    (hb : (S.atlas.charts p).chart.chart a.val = originalCollarAmbient x d S.completion false b)
    (ins : b.2.val < β) :
    (ofD5 x d S hn g β D5 p a ha b hb ins).clockBound = β :=
  (ofD5WithClockBound x d S hn g β D5 p a ha b hb ins).property

end P012IncomingSelection
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812.P012IncomingSelection.originalSpec
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812.P012IncomingSelection.certificate
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812.P012IncomingSelection.ofD5
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812.P012IncomingSelection.ofD5_clockBound
