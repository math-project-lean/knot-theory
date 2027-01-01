import Joint893Registered
import Outgoing889TwoPoint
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

theorem outgoing893_actual_four (hn : 0<n) (hS : S.GeometryConditions) (k : Circle)
    (g : ∀_z : CapFilledCarrier x d n,E4→L[ℝ] E4→L[ℝ]ℝ)
    (σ : Measure (CapFilledCarrier x d n)) (ν : Measure ClosedBall4)
    (W0 : TopologicalSpace.Opens (CapFilledCarrier x d n)) (V0 : TopologicalSpace.Opens ClosedBall4)
    (phys : ActualOutgoingPhysicalTuple x d n S hn k g σ ν W0 V0)
    (p : Completion.Surface d.disk) (a : axisPlane) (δ : ℝ)
    (L : C(axisBox a δ,ActualOutgoingFilledSeam x d n))
    (emb : IsOpenEmbedding (fun q => (L q).val.2))
    {radius:ℝ} {hd:δ≤radius} {U₀ W₀:Set (ActualOutgoingFilledSeam x d n)}
    {E₀:punctBox (a:=a) (R:=radius) ≃ₜ U₀} {F₀:punctBox (a:=a) (R:=δ) ≃ₜ W₀}
    (inv:Original829InverseData hd U₀ W₀ E₀ F₀ L (fun z:ActualOutgoingFilledSeam x d n=>z.val.2)
      (range (capBranchInclusion x d n)))
    (q₀ : axisBox a δ) (es : Coord 4 ≃L[ℝ] Model 4) (et : Coord 4 ≃L[ℝ] E4) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    (∀q z : axisBox a δ,
      ambientIntrinsic 𝓘(ℝ,Model 4)
        (actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p))
        (range (originalBoxPos (a:=a) (R:=δ))) (originalBoxPos q) (originalBoxPos z) =
      ambientIntrinsic (𝓡∂4) g (range (fun q => (L q).val.2)) (L q).val.2 (L z).val.2) →
    let E:=outgoing884Pair x d n hn a δ L emb q₀ es et
    let r:=outgoing865SameInteriorLift x d n hn L q₀
    let j:=outgoing877CoordinateChart x d n hn r et
    let B:=range (fun q=>(L q).val.2)
    let source:=fun u v:Coord 4=>(ambientIntrinsic 𝓘(ℝ,Model 4)
       (actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p))
       (range (originalBoxPos (a:=a) (R:=δ))) (es u) (es v)).toReal^2
    let target:=fun u v:Coord 4=>(ambientIntrinsic (𝓡∂4) g B (j u) (j v)).toReal^2
    ∃A:Set (Coord 4),Four890PhysicalCoordinates j (range (capBranchInclusion x d n)) E
      source target A (es.symm (originalBoxPos q₀)):=by
  letI:=capFilledChartedSpace x d n hn
  letI:=capFilledIsManifold x d n hn
  intro dlaw E r j B source target
  obtain ⟨oU,oO,sT,pT,N,_,_,nO,A,oA,cA,Ain,an,pair⟩:=
    outgoing889_two_point_same_domains x d n S hn hS k g σ ν W0 V0 phys p a δ L emb q₀ es et dlaw
  let U:=es ⁻¹' range (originalBoxPos (a:=a) (R:=δ))
  let O:=outgoing877ChartWindow x d n hn r et B
  let P:=fun y=>tensorMatrix (GC05.originalTensor x d S p es y)
  let T:=fun y=>tensorMatrix (chart872Tensor (𝓡∂4) g j y)
  have sP:=tensorMatrix_contDiffOn _ U (GC05.original868_tensor_smooth x d S p hS es).contDiffOn
  refine ⟨A,registered890_actual_four_metric inv emb q₀ (outgoing884Source a δ es)
    (outgoing884_source_openEmbedding a δ es) j P T U O oU oO sP
    (fun y _=>GC05.original868_coeff_pos x d S p es y) sT pT source target A oA cA (fun _ h=>(Ain h).1)
    (fun _ h=>(Ain h).2) (fun _ h=>nO (an h)) (fun u hu v hv=>(pair u hu v hv).1) ?_ ?_⟩
  · intro u hu v hv
    have h:=(pair u hu v hv).2.1
    exact congrArg (fun t:ℝ=>t^2)
      ((congrArg ENNReal.toReal h.symm).trans (ENNReal.toReal_ofReal (gc887_intrinsic_nonneg P U u v)))
  · rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
    have h:=(pair u hu v hv).2.2.1
    exact congrArg (fun t:ℝ=>t^2)
      ((congrArg ENNReal.toReal h.symm).trans (ENNReal.toReal_ofReal (gc887_intrinsic_nonneg T O (E u) (E v))))
#print axioms outgoing893_actual_four
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
