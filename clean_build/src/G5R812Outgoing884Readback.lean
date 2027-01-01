import G5R812Outgoing884Source
import Rescue920CoordinateDomains
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Repair809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Rescue920
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.G5R812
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
open scoped Topology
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

theorem outgoing884_domains (hn : 0<n) (a : axisPlane) (δ : ℝ)
    (L : C(axisBox a δ,ActualOutgoingFilledSeam x d n))
    (emb : IsOpenEmbedding (fun q => (L q).val.2))
    (q₀ : axisBox a δ) (es : Coord 4 ≃L[ℝ] Model 4) (et : Coord 4 ≃L[ℝ] E4) :
    let P := outgoing884Pair x d n hn a δ L emb q₀ es et
    let J := outgoing877CoordinateChart x d n hn (outgoing865SameInteriorLift x d n hn L q₀) et
    (∀u,u∈P.source ↔ ∃q,es.symm (originalBoxPos q)=u ∧ (L q).val.2∈J.target) ∧
    (∀v,v∈P.target ↔ v∈J.source ∧ J v∈range (fun q => (L q).val.2)) := by
  dsimp only
  constructor
  · intro u
    exact coordinate880_source_iff q₀ _ _ _ emb _ u
  · intro v
    exact coordinate880_target_iff q₀ _ _ _ emb _ v

theorem outgoing884_forward (hn : 0<n) (a : axisPlane) (δ : ℝ)
    (L : C(axisBox a δ,ActualOutgoingFilledSeam x d n))
    (emb : IsOpenEmbedding (fun q => (L q).val.2))
    (q₀ : axisBox a δ) (es : Coord 4 ≃L[ℝ] Model 4) (et : Coord 4 ≃L[ℝ] E4)
    (q : axisBox a δ)
    (mem : (L q).val.2∈(outgoing877CoordinateChart x d n hn
      (outgoing865SameInteriorLift x d n hn L q₀) et).target) :
    let P := outgoing884Pair x d n hn a δ L emb q₀ es et
    let J := outgoing877CoordinateChart x d n hn (outgoing865SameInteriorLift x d n hn L q₀) et
    es.symm (originalBoxPos q)∈P.source ∧
      P (es.symm (originalBoxPos q))=J.symm (L q).val.2 ∧
      J (P (es.symm (originalBoxPos q)))=(L q).val.2 ∧
      P.symm (P (es.symm (originalBoxPos q)))=es.symm (originalBoxPos q) := by
  dsimp only
  have h := coordinate880_forward_readback q₀ (outgoing884Source a δ es)
    (outgoing884_source_openEmbedding a δ es) (fun q => (L q).val.2) emb
    (outgoing877CoordinateChart x d n hn (outgoing865SameInteriorLift x d n hn L q₀) et) q mem
  refine ⟨h.1,h.2.1,?_,?_⟩
  · exact (congrArg (outgoing877CoordinateChart x d n hn (outgoing865SameInteriorLift x d n hn L q₀) et)
      h.2.1).trans ((outgoing877CoordinateChart x d n hn
        (outgoing865SameInteriorLift x d n hn L q₀) et).right_inv mem)
  · exact (outgoing884Pair x d n hn a δ L emb q₀ es et).left_inv h.1

theorem outgoing884_center (hn : 0<n) (a : axisPlane) (δ : ℝ)
    (L : C(axisBox a δ,ActualOutgoingFilledSeam x d n))
    (emb : IsOpenEmbedding (fun q => (L q).val.2))
    (q₀ : axisBox a δ) (es : Coord 4 ≃L[ℝ] Model 4) (et : Coord 4 ≃L[ℝ] E4) :
    let P := outgoing884Pair x d n hn a δ L emb q₀ es et
    let J := outgoing877CoordinateChart x d n hn (outgoing865SameInteriorLift x d n hn L q₀) et
    es.symm (originalBoxPos q₀)∈P.source ∧
      P (es.symm (originalBoxPos q₀))=J.symm (L q₀).val.2 ∧
      J (P (es.symm (originalBoxPos q₀)))=(L q₀).val.2 ∧
      P.symm (P (es.symm (originalBoxPos q₀)))=es.symm (originalBoxPos q₀) := by
  exact outgoing884_forward x d n hn a δ L emb q₀ es et q₀
    (outgoing877_chart_center_mem x d n hn (outgoing865SameInteriorLift x d n hn L q₀) et)

theorem outgoing884_inverse_germs (hn : 0<n) (a : axisPlane) (δ : ℝ)
    (L : C(axisBox a δ,ActualOutgoingFilledSeam x d n))
    (emb : IsOpenEmbedding (fun q => (L q).val.2))
    (q₀ : axisBox a δ) (es : Coord 4 ≃L[ℝ] Model 4) (et : Coord 4 ≃L[ℝ] E4) :
    let P := outgoing884Pair x d n hn a δ L emb q₀ es et
    let u := es.symm (originalBoxPos q₀)
    ContinuousAt P u ∧ ContinuousAt P.symm (P u) ∧
      (P.symm ∘ P) =ᶠ[𝓝 u] id ∧ (P ∘ P.symm) =ᶠ[𝓝 (P u)] id ∧
      fderiv ℝ (P.symm ∘ P) u = ContinuousLinearMap.id ℝ (Coord 4) ∧
      fderiv ℝ (P ∘ P.symm) (P u) = ContinuousLinearMap.id ℝ (Coord 4) := by
  exact coordinate880_local_inverse_germs _ _ (outgoing884_center x d n hn a δ L emb q₀ es et).1
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.G5R812
