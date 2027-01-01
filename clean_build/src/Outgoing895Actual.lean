import Native895Smooth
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
attribute [local reducible] ActualOutgoingFilledSeam punctBox axisPlane axisBox fullDisk
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff



open GC03 GC06

theorem outgoing895_same_representative_smooth (hn : 0<n) (a : axisPlane) (δ : ℝ)
    (L : C(axisBox a δ,ActualOutgoingFilledSeam x d n))
    (emb : IsOpenEmbedding (fun q => (L q).val.2))
    (q₀ : axisBox a δ) (es : Coord 4 ≃L[ℝ] Model 4) (et : Coord 4 ≃L[ℝ] E4)
    (A : Set (Coord 4)) (oA : IsOpen A) :
    letI := capFilledChartedSpace x d n hn
    let P := outgoing884Pair x d n hn a δ L emb q₀ es et
    let J := outgoing877CoordinateChart x d n hn (outgoing865SameInteriorLift x d n hn L q₀) et
    A⊆P.source → MapsTo P A J.source →
    ContDiffOn ℝ ∞ P A → ContDiffOn ℝ ∞ P.symm (P '' A) →
    ContMDiffOn 𝓘(ℝ,Model 4) (𝓡∂4) ∞ (native895Forward es P J) (es '' A) ∧
    ContMDiffOn (𝓡∂4) 𝓘(ℝ,Model 4) ∞ (native895Inverse es P J) (J '' (P '' A)) ∧
    IsOpen (es '' A) ∧ IsOpen (J '' (P '' A)) ∧
    LeftInvOn (native895Inverse es P J) (native895Forward es P J) (es '' A) ∧
    RightInvOn (native895Inverse es P J) (native895Forward es P J) (J '' (P '' A)) := by
  letI := capFilledChartedSpace x d n hn
  intro P J sub maps hp hi
  have cj := outgoing877_coordinate_smooth_infty x d n hn (outgoing865SameInteriorLift x d n hn L q₀) et
  have sm := native895_smooth_readback (𝓡∂4) es P J A oA sub maps hp hi cj.1 cj.2
  have dm := native895_domains_and_inverse es P J A oA sub maps
  exact ⟨sm.1,sm.2,dm.1,dm.2.1,dm.2.2.2.2.1,dm.2.2.2.2.2⟩

theorem outgoing895_literal_maps (hn : 0<n) (a : axisPlane) (δ : ℝ)
    (L : C(axisBox a δ,ActualOutgoingFilledSeam x d n))
    (emb : IsOpenEmbedding (fun q => (L q).val.2))
    (q₀ : axisBox a δ) (es : Coord 4 ≃L[ℝ] Model 4) (et : Coord 4 ≃L[ℝ] E4)
    (q : axisBox a δ)
    (mem : (L q).val.2∈(outgoing877CoordinateChart x d n hn
      (outgoing865SameInteriorLift x d n hn L q₀) et).target) :
    let P := outgoing884Pair x d n hn a δ L emb q₀ es et
    let J := outgoing877CoordinateChart x d n hn (outgoing865SameInteriorLift x d n hn L q₀) et
    native895Forward es P J (originalBoxPos q)=(L q).val.2 ∧
    native895Inverse es P J (L q).val.2=originalBoxPos q := by
  intro P J
  have h := outgoing884_forward x d n hn a δ L emb q₀ es et q mem
  refine ⟨h.2.2.1,?_⟩
  have hf : P (es.symm (originalBoxPos q))=J.symm (L q).val.2 := h.2.1
  change es (P.symm (J.symm (L q).val.2))=originalBoxPos q
  rw [←hf]
  have hi : P.symm (P (es.symm (originalBoxPos q)))=es.symm (originalBoxPos q) := h.2.2.2
  rw [hi,es.apply_symm_apply]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
