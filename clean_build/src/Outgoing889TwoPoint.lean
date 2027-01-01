import Outgoing889PhysicalTransfer
import Open888SynchronizedV2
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

theorem outgoing889_two_point_same_domains (hn : 0<n) (hS : S.GeometryConditions) (k : Circle)
    (g : ∀_z : CapFilledCarrier x d n,E4→L[ℝ] E4→L[ℝ]ℝ)
    (σ : Measure (CapFilledCarrier x d n)) (ν : Measure ClosedBall4)
    (W0 : TopologicalSpace.Opens (CapFilledCarrier x d n)) (V0 : TopologicalSpace.Opens ClosedBall4)
    (phys : ActualOutgoingPhysicalTuple x d n S hn k g σ ν W0 V0)
    (p : Completion.Surface d.disk) (a : axisPlane) (δ : ℝ)
    (L : C(axisBox a δ,ActualOutgoingFilledSeam x d n))
    (emb : IsOpenEmbedding (fun q => (L q).val.2))
    (q₀ : axisBox a δ) (es : Coord 4 ≃L[ℝ] Model 4) (et : Coord 4 ≃L[ℝ] E4) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    (∀q z : axisBox a δ,
      ambientIntrinsic 𝓘(ℝ,Model 4)
        (actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p))
        (range (originalBoxPos (a:=a) (R:=δ))) (originalBoxPos q) (originalBoxPos z) =
      ambientIntrinsic (𝓡∂4) g (range (fun q => (L q).val.2)) (L q).val.2 (L z).val.2) →
    let P := outgoing884Pair x d n hn a δ L emb q₀ es et
    let r := outgoing865SameInteriorLift x d n hn L q₀
    let J := outgoing877CoordinateChart x d n hn r et
    let B := range (fun q => (L q).val.2)
    let U := es ⁻¹' range (originalBoxPos (a:=a) (R:=δ))
    let O := outgoing877ChartWindow x d n hn r et B
    let TS := fun y => tensorMatrix (GC05.originalTensor x d S p es y)
    let TT := fun y => tensorMatrix (chart872Tensor (𝓡∂4) g J y)
    IsOpen U ∧ IsOpen O ∧
    (∀i j,ContDiffOn ℝ ∞ (fun y => TT y i j) O) ∧ (∀y∈O,(TT y).PosDef) ∧
    ∃N : Set (Coord 4),IsOpen N ∧ J.symm r.val∈N ∧ N⊆O ∧
    ∃A : Set (Coord 4),IsOpen A ∧ es.symm (originalBoxPos q₀)∈A ∧
      A⊆U∩P.source ∧ MapsTo P A N ∧
      ∀u∈A,∀v∈A,
        intrinsicBoxDistance TT O (P u) (P v)=intrinsicBoxDistance TS U u v ∧
        ENNReal.ofReal (intrinsicBoxDistance TS U u v)=
          ambientIntrinsic 𝓘(ℝ,Model 4)
            (actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p))
            (range (originalBoxPos (a:=a) (R:=δ))) (es u) (es v) ∧
        ENNReal.ofReal (intrinsicBoxDistance TT O (P u) (P v))=
          ambientIntrinsic (𝓡∂4) g B (J (P u)) (J (P v)) ∧
        ambientIntrinsic 𝓘(ℝ,Model 4)
            (actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p))
            (range (originalBoxPos (a:=a) (R:=δ))) (es u) (es v)=
          ambientIntrinsic (𝓡∂4) g B (J (P u)) (J (P v)) ∧
        ambientIntrinsic 𝓘(ℝ,Model 4)
            (actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p))
            (range (originalBoxPos (a:=a) (R:=δ))) (es u) (es v)≠⊤ ∧
        ambientIntrinsic (𝓡∂4) g B (J (P u)) (J (P v))≠⊤ := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro cmp P r J B U O TS TT
  have oU : IsOpen U := (original786_fullBox_openEmbedding a δ).isOpen_range.preimage es.continuous
  have cU : es.symm (originalBoxPos q₀)∈U := by
    change es (es.symm (originalBoxPos q₀))∈range (originalBoxPos (a:=a) (R:=δ))
    rw [es.apply_symm_apply]
    exact ⟨q₀,rfl⟩
  obtain ⟨V,oV,cV,vU,srcLaw⟩ := source887_same_O_two_point x d S p es hS U oU _ cU
  obtain ⟨oO,N,oN,cN,nO,tgtLaw⟩ :=
    outgoing886_same_L_nearby_distance x d n S hn k g σ ν W0 V0 phys L emb q₀ et
  have centre := outgoing884_center x d n hn a δ L emb q₀ es et
  have pc : P (es.symm (originalBoxPos q₀))=J.symm r.val := centre.2.1
  have pn : P (es.symm (originalBoxPos q₀))∈N := by rw [pc]; exact cN
  obtain ⟨A,oA,cA,av,an⟩ := open888_synchronized P _ centre.1 V N oV cV oN pn
  have au : A⊆U∩P.source := fun y hy => ⟨vU (av hy).1,(av hy).2⟩
  have domain : es '' U=range (originalBoxPos (a:=a) (R:=δ)) := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact hz
    · intro hy
      exact ⟨es.symm y,by simpa only [U,mem_preimage,es.apply_symm_apply] using hy,es.apply_symm_apply y⟩
  have coeff := outgoing882_actual_coefficients x d n S hn k g σ ν W0 V0 phys r et
  have subJ : O⊆J.source := fun _ h => h.1
  refine ⟨oU,oO,(fun i j => (coeff.1 i j).mono subJ),
    (fun y hy => coeff.2 y (subJ hy)),N,oN,cN,nO,A,oA,cA,au,an,?_⟩
  intro u hu v hv
  have src := srcLaw u (av hu).1 v (av hv).1
  rw [domain] at src
  have tgt := tgtLaw (P u) (an hu) (P v) (an hv)
  have pair := outgoing889_physical_pairwise_transfer x d n S hn g p a δ L emb q₀ es et cmp
    u (au hu).2 v (au hv).2
  refine ⟨gc887_intrinsic_ofReal_injective TT O (P u) (P v) TS U u v
    (tgt.trans (pair.symm.trans src)),src.symm,tgt,pair,?_,?_⟩
  · rw [src]
    exact ENNReal.ofReal_ne_top
  · rw [←tgt]
    exact ENNReal.ofReal_ne_top
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
