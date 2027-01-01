/- P012 fixed-radius/fixed-L replay against the hash-locked current GG05 inputs. Old C0 resynthesis wrappers and unused unavailable imports are omitted. -/
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG05

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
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
local instance p012_GG31SignedNativeReadbackChartPacket_local_1 : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance p012_GG31SignedNativeReadbackChartPacket_local_2 : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapBranchedTopology SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
open UniformSpace
local instance p012_GG31SignedNativeReadbackChartPacket_local_3 (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
local instance p012_GG31SignedNativeReadbackChartPacket_local_4 : MeasurableSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (MeasurableSpace ↥(actualTwoCapComplementOpen x d S.completion))
local instance p012_GG31SignedNativeReadbackChartPacket_local_5 : BorelSpace (ActualTwoCapComplement x d S.completion) :=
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

/- The exact native F and companion physical clock from this very D5 lift. -/
abbrev GG31OriginalIncomingFullNativeCharts
    (p : Completion.Surface d.disk) (a : axisPlane) (δ : ℝ)
    (L : C(axisBox a δ, IncomingNativeFilledSeam x d n)) : Prop :=
    ∀ q₀ : axisBox a δ, ∃ V : Set (Model 4), IsOpen V ∧ originalBoxPos q₀ ∈ V ∧
    ∃ F : Model 4 → incomingCapBall,
      ContMDiffOn 𝓘(ℝ,Model 4) 𝓘(ℝ,E4) ∞ F V ∧
      (∀ q : axisBox a δ, F (originalBoxPos q) = incoming773LiftPoint x d n (L q)) ∧
    ∃ κ : Model 4 → UnitS3 × capAttachmentTimeOpen x d,
      (∀ q : axisBox a δ, κ (originalBoxPos q) = (L q).val.1) ∧
      ((fun y => (incomingNativeBallMap n y).val) ∘ F) =ᶠ[𝓝 (originalBoxPos q₀)]
          ((fun b => (incomingAttachmentCapPoint x d b).val) ∘ κ) ∧
      (originalCollarAmbient x d S.completion false ∘ κ) =ᶠ[𝓝 (originalBoxPos q₀)]
        uniformizingMap S.completion n (S.atlas.charts p).chart ∧
      (originalBoxPos q₀ ∈ OffAxisSource (G:=S.completion) n (S.atlas.charts p).chart →
        ContMDiffAt 𝓘(ℝ,Model 4) ambientEndModel ∞ κ (originalBoxPos q₀))

/- Readback of the witnessed actual selected incoming full box, in the
registered GG07 original C0 cohort. The cap and ambient posting are literal. -/
def OriginalGG07IncomingNativeReadbackWithD5DeckChartPacket (p : Completion.Surface d.disk) (a : axisPlane) (δ : ℝ)
    (L : C(axisBox a δ, IncomingNativeFilledSeam x d n)) : Prop :=
  0 < δ ∧
    (∃ hn : 0<n, KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Incoming829DeckData x d n hn L) ∧
    IsOpenEmbedding (fun q => incoming773LiftPoint x d n (L q)) ∧
    (∀ q, originalCollarAmbient x d S.completion false (L q).val.1 =
      uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q)) ∧
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ hρ : ρ ≤ δ,
      (∀ q : axisBox a ρ, originalBoxPos (full778_shrink hρ q) ∈
        uniformizingSource S.completion n (S.atlas.charts p).chart) ∧
    GG31OriginalIncomingFullNativeCharts x d n S p a δ L

theorem originalGG07IncomingNativeReadback_of_window812WithD5DeckChartPacket
    (hn : 0<n) (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (β : ℝ) (D5 : GG05Data x d n S hn g β)
    (p : Completion.Surface d.disk) (a : axisPlane)
    (ha : a.val ∈ (S.atlas.charts p).chart.chart.source)
    (b : UnitS3 × capAttachmentTimeOpen x d)
    (hb : (S.atlas.charts p).chart.chart a.val = originalCollarAmbient x d S.completion false b)
    (ins : b.2.val < β) :
    ∃ δ : ℝ, ∃ L : C(axisBox a δ, IncomingNativeFilledSeam x d n),
      OriginalGG07IncomingNativeReadbackWithD5DeckChartPacket x d n S p a δ L := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  obtain ⟨r,hr,U,hU,E₀,δ,hδ,hδr,W,hW,hWU,F,hshrink,htime,L,hop,hreg,post,hInv,deck,
      ρ,hρ,hρδ,hsupport,charts⟩ := D5.incoming p a ha b hb ins
  refine ⟨δ,L,hδ,⟨hn,deck⟩,hop,post,ρ,hρ,hρδ,hsupport,?_⟩
  intro q₀
  let es := original891SourceFrame
  let et := original891TargetFrame
  let s := fun q : axisBox a δ => es.symm (originalBoxPos q)
  let hs := es.symm.toHomeomorph.isOpenEmbedding.comp (original786_fullBox_openEmbedding a δ)
  let t := fun q : axisBox a δ => incoming773LiftPoint x d n (L q)
  let J := incoming863InverseChart (t q₀)
  let j := incoming872CoordinateChart (t q₀) et
  let E := Geometry.GG02.coordinate880Partial q₀ s hs t hop j
  have hJtarget : J.target = Set.univ :=
    (incoming863_chart_geometry (t q₀)).2.1
  have htarget (q : axisBox a δ) : t q ∈ j.target := by
    change t q ∈ J.target ∧ J.symm (t q) ∈
      et.toHomeomorph.toOpenPartialHomeomorph.target
    constructor
    · rw [hJtarget]
      trivial
    · exact Set.mem_univ _
  obtain ⟨A,hFour,hF,_hInv,hOpenV,_hOpenT,_hLeft,_hRight,_hSlots,_hOrient,clock,_hAxis⟩ :=
    charts q₀
  have hCenter : s q₀ ∈ A := hFour.2.1
  have hmem : originalBoxPos q₀ ∈ es '' A := ⟨s q₀,hCenter,es.apply_symm_apply _⟩
  refine ⟨es '' A,hOpenV,hmem,native895Forward es E j,hF,?_,clock⟩
  intro q
  have hEq : E (s q) = j.symm (t q) :=
    (Geometry.GG02.coordinate880_forward_readback q₀ s hs t hop j q (htarget q)).2.1
  change j (E (s q)) = t q
  rw [hEq,j.right_inv (htarget q)]

/- No added D5, chart, or unrelated metric assumption: invoke the adopted
GG07 theorem of the same original x,d,n,S and original C0 data. -/
#print Incoming933SignedNativeWindow
#print axioms originalGG07IncomingNativeReadback_of_window812WithD5DeckChartPacket
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812
