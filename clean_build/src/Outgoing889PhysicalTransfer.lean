import Outgoing889Gate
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

theorem outgoing889_physical_pairwise_transfer (hn : 0<n)
    (g : ∀_z : CapFilledCarrier x d n,E4→L[ℝ] E4→L[ℝ]ℝ)
    (p : Completion.Surface d.disk) (a : axisPlane) (δ : ℝ)
    (L : C(axisBox a δ,ActualOutgoingFilledSeam x d n))
    (emb : IsOpenEmbedding (fun q => (L q).val.2))
    (q₀ : axisBox a δ) (es : Coord 4 ≃L[ℝ] Model 4) (et : Coord 4 ≃L[ℝ] E4) :
    letI := capFilledChartedSpace x d n hn
    (∀q z : axisBox a δ,
      ambientIntrinsic 𝓘(ℝ,Model 4)
        (actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p))
        (range (originalBoxPos (a:=a) (R:=δ))) (originalBoxPos q) (originalBoxPos z) =
      ambientIntrinsic (𝓡∂4) g (range (fun q => (L q).val.2)) (L q).val.2 (L z).val.2) →
    let P := outgoing884Pair x d n hn a δ L emb q₀ es et
    let J := outgoing877CoordinateChart x d n hn (outgoing865SameInteriorLift x d n hn L q₀) et
    ∀u∈P.source,∀v∈P.source,
      ambientIntrinsic 𝓘(ℝ,Model 4)
        (actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p))
        (range (originalBoxPos (a:=a) (R:=δ))) (es u) (es v) =
      ambientIntrinsic (𝓡∂4) g (range (fun q => (L q).val.2)) (J (P u)) (J (P v)) := by
  letI := capFilledChartedSpace x d n hn
  intro cmp P J u hu v hv
  have hd := outgoing884_domains x d n hn a δ L emb q₀ es et
  obtain ⟨q,hq,hqJ⟩ := (hd.1 u).mp hu
  obtain ⟨z,hz,hzJ⟩ := (hd.1 v).mp hv
  have fq := (outgoing884_forward x d n hn a δ L emb q₀ es et q hqJ).2.2.1
  have fz := (outgoing884_forward x d n hn a δ L emb q₀ es et z hzJ).2.2.1
  change J (P (es.symm (originalBoxPos q)))=(L q).val.2 at fq
  change J (P (es.symm (originalBoxPos z)))=(L z).val.2 at fz
  rw [←hq,←hz,es.apply_symm_apply,es.apply_symm_apply,fq,fz]
  exact cmp q z
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
