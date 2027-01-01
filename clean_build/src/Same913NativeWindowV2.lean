import Joint913Native
import Outgoing906OriginalGermsV3
import Posted906AllSlotsChain
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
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
/-- Retain the one literal signed GG03 chart, its original restricted posting and
full physical inverse. Use its own s/j partial map for EVERY point, including the axis,
in the fixed original frames (no additional coordinate-frame premise). -/
def Incoming913NativeWindow (hn:0<n) (β:ℝ) (p:Completion.Surface d.disk) (a:axisPlane):Prop:=
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  ∃r:ℝ,0<r ∧ ∃U:Set (IncomingNativeFilledSeam x d n),IsOpen U ∧
  ∃E₀:punctBox (a:=a) (R:=r) ≃ₜ U,
  ∃δ:ℝ,0<δ ∧ ∃hd:δ≤r,∃W:Set (IncomingNativeFilledSeam x d n),IsOpen W ∧ W⊆U ∧
  ∃F:punctBox (a:=a) (R:=δ) ≃ₜ W,
  (∀q,(F q).val=(E₀ (signed770_shrink hd q)).val) ∧ (∀q,(F q).val.val.1.2.val<β) ∧
  ∃ L:C(axisBox a δ,IncomingNativeFilledSeam x d n),
  ∃ op:IsOpenEmbedding (fun q=>incoming773LiftPoint x d n (L q)),
  (∀q:punctBox (a:=a) (R:=δ),L (incDiskBox q)=(F q).val) ∧
  (∀q,originalCollarAmbient x d S.completion false (L q).val.1=uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q)) ∧
  Original829InverseData hd U W E₀ F L (incoming773LiftPoint x d n) incomingCapDivisor ∧
  Incoming829DeckData x d n hn L ∧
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
  let target:=fun u v:Coord 4=>(ambientIntrinsic 𝓘(ℝ,E4) (incomingGlobalTensor x d S hn) (range t) (j u) (j v)).toReal^2
  ∃A:Set (Coord 4),Four890PhysicalCoordinates j incomingCapDivisor E source target A (s q₀) ∧
    ContMDiffOn 𝓘(ℝ,Model 4) 𝓘(ℝ,E4) ∞ (native895Forward es E j) (es '' A) ∧
    ContMDiffOn 𝓘(ℝ,E4) 𝓘(ℝ,Model 4) ∞ (native895Inverse es E j) (j '' (E '' A)) ∧
    IsOpen (es '' A) ∧ IsOpen (j '' (E '' A)) ∧
    LeftInvOn (native895Inverse es E j) (native895Forward es E j) (es '' A) ∧
    RightInvOn (native895Inverse es E j) (native895Forward es E j) (j '' (E '' A)) ∧
    Native900Slots 𝓘(ℝ,E4) (native895Forward es E j) (native895Inverse es E j) (es '' A) (j '' (E '' A)) ∧
    (∃k:Model 4→UnitS3 × capAttachmentTimeOpen x d,
     (∀q:axisBox a δ,k (originalBoxPos q)=(L q).val.1) ∧
     ((fun y=>(incomingNativeBallMap n y).val) ∘ native895Forward es E j) =ᶠ[𝓝 (originalBoxPos q₀)] ((fun b=>(incomingAttachmentCapPoint x d b).val) ∘ k) ∧
     (originalCollarAmbient x d S.completion false ∘ k) =ᶠ[𝓝 (originalBoxPos q₀)] uniformizingMap S.completion n (S.atlas.charts p).chart ∧
     (originalBoxPos q₀∈OffAxisSource (G:=S.completion) n (S.atlas.charts p).chart →
        ContMDiffAt 𝓘(ℝ,Model 4) ambientEndModel ∞ k (originalBoxPos q₀))) ∧
    (q₀.2.val=0 →
     ∃A':Set (Coord 4),IsOpen A' ∧ s q₀∈A' ∧ A'⊆A ∧
     ∀v∈A',(incomingMetricDeck n 1) (native895Forward es E j (es v))∈j '' (E '' A) ∧
       Deck898Germ 𝓘(ℝ,E4) (native895Forward es E j) (native895Inverse es E j) (incomingMetricDeck n 1) (es v))

def Outgoing913NativeWindow (hn:0<n)
    (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ] E4→L[ℝ]ℝ) (β:ℝ) (p:Completion.Surface d.disk) (a:axisPlane):Prop:=
    letI:=S.completion.ambientCharts
    letI:=S.completion.ambientManifold
    letI:=capFilledChartedSpace x d n hn
    letI:=capFilledIsManifold x d n hn
    ∃r:ℝ,0<r ∧ ∃U:Set (ActualOutgoingFilledSeam x d n),IsOpen U ∧
    ∃E₀:punctBox (a:=a) (R:=r) ≃ₜ U,
    ∃δ:ℝ,0<δ ∧ ∃hd:δ≤r,∃W:Set (ActualOutgoingFilledSeam x d n),IsOpen W ∧ W⊆U ∧
    ∃F:punctBox (a:=a) (R:=δ) ≃ₜ W,
    (∀q,(F q).val=(E₀ (signed770_shrink hd q)).val) ∧ (∀q,(F q).val.val.1.2.val<β) ∧
    ∃ L:C(axisBox a δ,ActualOutgoingFilledSeam x d n),
    ∃ emb:IsOpenEmbedding (fun q=>(L q).val.2),
    (∀q:punctBox (a:=a) (R:=δ),L (incDiskBox q)=(F q).val) ∧
    (∀q,originalCollarAmbient x d S.completion true (L q).val.1=uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q)) ∧
    Original829InverseData hd U W E₀ F L (fun z:ActualOutgoingFilledSeam x d n=>z.val.2) (range (capBranchInclusion x d n)) ∧
    Outgoing822DeckData x d n hn L ∧
    (∀ q:axisBox a δ,originalBoxPos q∈uniformizingSource S.completion n (S.atlas.charts p).chart) ∧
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

structure Registered913Native (hn:0<n) (g:∀_z:CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) (gamma:ℝ) : Prop where
  incoming : letI:=S.completion.ambientCharts
             letI:=S.completion.ambientManifold
             ∀(p:Completion.Surface d.disk) (a:axisPlane),a.val∈(S.atlas.charts p).chart.chart.source →
    ∀b:UnitS3 × capAttachmentTimeOpen x d,(S.atlas.charts p).chart.chart a.val=originalCollarAmbient x d S.completion false b →
      b.2.val<gamma → Incoming913NativeWindow x d n S hn gamma p a
  outgoing : letI:=S.completion.ambientCharts
             letI:=S.completion.ambientManifold
             ∀(p:Completion.Surface d.disk) (a:axisPlane),a.val∈(S.atlas.charts p).chart.chart.source →
    ∀b:UnitS3 × capAttachmentTimeOpen x d,(S.atlas.charts p).chart.chart a.val=originalCollarAmbient x d S.completion true b →
      b.2.val<gamma → Outgoing913NativeWindow x d n S hn g gamma p a
/-- Both signed fields are constructed from one already chosen physical tuple and one
canonical D3, not spliced from independent signed completions. -/

theorem Registered913Native.ofDeckFour (hn:0<n)
    (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ] E4→L[ℝ]ℝ)
    (β:ℝ) (D0:Registered913DeckFour x d n S hn g β):Registered913Native x d n S hn g β:=by
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  constructor
  · intro p a ha b hb ins
    obtain ⟨r,hr,U,ou,E₀,δ,hd,le,W,ow,wu,F,ag,act,L,op,agree,post,inv,dd,packet⟩:=D0.incoming p a ha b hb ins
    refine ⟨r,hr,U,ou,E₀,δ,hd,le,W,ow,wu,F,ag,act,L,op,agree,post,inv,dd,?_⟩
    intro q₀ es et s hs t j E source target
    obtain ⟨A,hA⟩:=packet q₀
    have oa:=hA.1
    have ua:=hA.2.1
    have sub:=hA.2.2.1
    have fw:=hA.2.2.2.1
    have bw:=hA.2.2.2.2.1
    have maps:MapsTo E A j.source:=by
      intro z hz
      have tar:=E.map_source (sub hz)
      exact ((coordinate880_target_iff q₀ s (es.symm.toHomeomorph.isOpenEmbedding.comp (original786_fullBox_openEmbedding a δ)) t op j (E z)).1 tar).1
    obtain ⟨fm,bm,fo,bo,li,ri⟩:=incoming895_same_chart_smooth (t q₀) es et E A oa sub maps fw bw
    have slots:=native900_primitive_packet 𝓘(ℝ,E4) es E j A fm bm fo bo li ri
    obtain ⟨k,kw,kcap,kpost⟩:=incoming906_same_L_ordinary_germs x d n S p a δ L op post q₀ es et
    refine ⟨A,hA,fm,bm,fo,bo,li,ri,slots,⟨k,kw,kcap,kpost,?_⟩,?_⟩
    · intro off
      exact posted906_native_parameter_punctured x d S p false _ off k kpost
    · intro axis
      exact incoming903_same_L_axis_neighborhood x d n hn a δ L op dd q₀ axis es et A oa ua sub maps fw bw
  · letI:=capFilledChartedSpace x d n hn
    letI:=capFilledIsManifold x d n hn
    intro p a ha b hb ins
    obtain ⟨r,hr,U,ou,E₀,δ,hd,le,W,ow,wu,F,ag,act,L,op,agree,post,inv,dd,sc,packet⟩:=D0.outgoing p a ha b hb ins
    refine ⟨r,hr,U,ou,E₀,δ,hd,le,W,ow,wu,F,ag,act,L,op,agree,post,inv,dd,sc,?_⟩
    intro q₀ es et E root j B source target
    let t:=fun q:axisBox a δ=>(L q).val.2
    obtain ⟨A,hA⟩:=packet q₀
    have oa:=hA.1
    have ua:=hA.2.1
    have sub:=hA.2.2.1
    have fw:=hA.2.2.2.1
    have bw:=hA.2.2.2.2.1
    have maps:MapsTo E A j.source:=by
      intro z hz
      have tar:=E.map_source (sub hz)
      exact ((coordinate880_target_iff q₀ (outgoing884Source a δ es) (outgoing884_source_openEmbedding a δ es) t op j (E z)).1 tar).1
    obtain ⟨fm,bm,fo,bo,li,ri⟩:=outgoing895_same_representative_smooth x d n hn a δ L op q₀ es et A oa sub maps fw bw
    have slots:=native900_primitive_packet (𝓡∂4) es E j A fm bm fo bo li ri
    obtain ⟨k,kw,kcap,kpost⟩:=outgoing906_same_L_ordinary_germs x d n S hn p a δ L op post q₀ es et
    refine ⟨A,hA,fm,bm,fo,bo,li,ri,slots,⟨k,kw,kcap,kpost,?_⟩,?_⟩
    · intro off
      exact posted906_native_parameter_punctured x d S p true _ off k kpost
    · intro axis
      have one:∀q,(L (full779_positive n q)).val.2=capFilledPositiveDeck x d n (L q).val.2:=fun q=>by simpa only [Function.iterate_one] using dd.1 q 1
      exact outgoing903_same_L_axis_neighborhood x d n hn a δ L op one q₀ axis es et A oa ua sub maps fw bw

#print axioms Registered913Native.ofDeckFour
end KnotHolonomy.ContractRevision20261117.SourceForward0306
