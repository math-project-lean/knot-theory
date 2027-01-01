import Registered937Restriction
import Incoming920RegisteredWindow
import Joint913Native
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
open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
open Geometry.GG06
def Incoming933SignedNativeWindow (hn:0<n) (β:ℝ) (p:Completion.Surface d.disk) (a:axisPlane):Prop:=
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
  ∃ρ:ℝ,0<ρ ∧ ∃hρ:ρ≤δ, (∀q:axisBox a ρ,originalBoxPos (full778_shrink hρ q)∈uniformizingSource S.completion n (S.atlas.charts p).chart) ∧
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
       Deck898Germ 𝓘(ℝ,E4) (native895Forward es E j) (native895Inverse es E j) (incomingMetricDeck n 1) (es v))

theorem incoming933_at_source_neighborhood (hn:0<n) (β:ℝ) (p:Completion.Surface d.disk) (a:axisPlane)
  (supply:∀δ:ℝ,0<δ → ∃ρ:ℝ,0<ρ ∧ ρ≤δ ∧ ∀q:axisBox a ρ,originalBoxPos q∈uniformizingSource S.completion n (S.atlas.charts p).chart) (D:Incoming920CalibratedWindow x d n S hn β p a) :
  Incoming933SignedNativeWindow x d n S hn β p a :=by
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  obtain ⟨r,hr,U,ou,E₀,δ,hd,le,W,ow,wu,F,ag,act,L,op,agree,post,inv,dd,_orig,packet⟩:=D
  obtain ⟨ρ,hρ,ld,sc⟩:=supply δ hd
  refine ⟨r,hr,U,ou,E₀,δ,hd,le,W,ow,wu,F,ag,act,L,op,agree,post,inv,dd,ρ,hρ,ld,(fun q=>sc q),?_⟩
  intro q₀ es et s hs t j E source target
  obtain ⟨A,hA,positive⟩:=packet q₀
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
  let Z:=uniformizingSource S.completion n (S.atlas.charts p).chart
  let B:=A ∩ es ⁻¹' Z
  have openB:IsOpen B:=oa.inter ((uniformizingSource_isOpen S.completion n (S.atlas.charts p).chart).preimage es.continuous)
  have inside:MapsTo es B Z:= fun _ h=>h.2
  have dens:=source910_cover_evaluated_density S.completion n (S.atlas.charts p).chart
  let wS:=fun v=>normalAmbientOrientationCoefficient S.completion (S.atlas.charts p).chart (normalUniformizingCoordinates n (es v))
  have signed:=registered937_restricted_density inv op q₀ s hs j source target A B wS (fun _=>1) hA openB inter_subset_left
    (dens.1.comp es.continuous.continuousOn inside) continuousOn_const
    (fun y hy=>dens.2 _ (inside hy)) (fun _ _=>one_ne_zero) (fun y hy reg=>positive y hy.1 reg)
  have central:originalBoxPos q₀∈Z → s q₀∈B:=by
    intro s0
    refine ⟨ua,?_⟩
    change es (es.symm (originalBoxPos q₀))∈Z
    rwa [es.apply_symm_apply]
  refine ⟨A,hA,fm,bm,fo,bo,li,ri,slots,⟨openB,central,signed⟩,⟨k,kw,kcap,kpost,?_⟩,?_⟩
  · intro off
    exact posted906_native_parameter_punctured x d S p false _ off k kpost
  · intro axis
    exact incoming903_same_L_axis_neighborhood x d n hn a δ L op dd q₀ axis es et A oa ua sub maps fw bw
#print axioms incoming933_at_source_neighborhood
end KnotHolonomy.ContractRevision20261117.SourceForward0306
