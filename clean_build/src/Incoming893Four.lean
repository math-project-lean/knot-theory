import Joint893Registered
import Incoming888TwoPointV2

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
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
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open ASDGeometry ASDAdjoint
open GG13 GG17 GG13CoverNative
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover SourceCapLocalNativeLift
open SourceActualSeifertCap
open GG01 GG25Canonical ASDNormalConventions
open SourceCapBranchedTopology SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel SourceActualCapContractibleCharts
set_option maxHeartbeats 500000
set_option allowUnsafeReducibility true in
attribute [local reducible] ActualOutgoingFilledSeam ActualOutgoingFilledSeam punctBox axisPlane axisBox fullDisk
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology


open SourceActualCapNativeCoverTransition SourceFiniteFourier
open SourceActualIncomingMetricDeck001


open SourceActualIncomingUnknotCollar001





open SourceActualIncomingBallNative001 SourceOpenCollarGluing


open SourceActualIncomingMetricDeck001

open SourceActualIncomingGlobalMetric001
open SourceOpenInclusionSmooth001
open GC03 GC06

open KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricRegularity
theorem incoming893_actual_four (hn : 0<n) (hS : S.GeometryConditions)
    (p : Completion.Surface d.disk) {a : axisPlane} {δ : ℝ}
    (L : C(axisBox a δ,IncomingNativeFilledSeam x d n))
    (op : IsOpenEmbedding (fun q => incoming773LiftPoint x d n (L q)))
    {r:ℝ} {hd:δ≤r} {U₀ W₀:Set (IncomingNativeFilledSeam x d n)}
    {E₀:punctBox (a:=a) (R:=r) ≃ₜ U₀} {F₀:punctBox (a:=a) (R:=δ) ≃ₜ W₀}
    (inv:Original829InverseData hd U₀ W₀ E₀ F₀ L (incoming773LiftPoint x d n) incomingCapDivisor)
    (distlaw : ∀ q r : axisBox a δ,
      ambientIntrinsic 𝓘(ℝ,Model 4)
        (actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p))
        (range (originalBoxPos (a:=a) (R:=δ))) (originalBoxPos q) (originalBoxPos r) =
      ambientIntrinsic 𝓘(ℝ,E4) (incomingGlobalTensor x d S hn)
        (range (fun z => incoming773LiftPoint x d n (L z)))
        (incoming773LiftPoint x d n (L q)) (incoming773LiftPoint x d n (L r)))
    (q₀ : axisBox a δ) (es : Coord 4 ≃L[ℝ] Model 4) (et : Coord 4 ≃L[ℝ] E4)
 :
  let s := fun q : axisBox a δ => es.symm (originalBoxPos q)
  let hs:=es.symm.toHomeomorph.isOpenEmbedding.comp (original786_fullBox_openEmbedding a δ)
  let t:=fun q=>incoming773LiftPoint x d n (L q)
  let j:=incoming872CoordinateChart (t q₀) et
  let E:=coordinate880Partial q₀ s hs t op j
  let source := fun u v:Coord 4 => (ambientIntrinsic 𝓘(ℝ,Model 4)
    (actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p))
    (range (originalBoxPos (a:=a) (R:=δ))) (es u) (es v)).toReal^2
  let target:=fun u v:Coord 4=>(ambientIntrinsic 𝓘(ℝ,E4) (incomingGlobalTensor x d S hn) (range t) (j u) (j v)).toReal^2
  ∃A:Set (Coord 4),Four890PhysicalCoordinates j incomingCapDivisor E source target A (s q₀) := by
  intro s hs t j E source target
  obtain ⟨O,oO,hc,subJ,inside⟩:=incoming878_exists_honest_domain x d n L op q₀ et
  obtain ⟨N,_,_,nO,A,oA,ua,Ain,an,pair⟩:=
    incoming888_two_point_same_domains x d n S hn hS p L op distlaw q₀ es et O oO hc subJ inside
  let U := es ⁻¹' range (originalBoxPos (a:=a) (R:=δ))
  have oU:IsOpen U:=(original786_fullBox_openEmbedding a δ).isOpen_range.preimage es.continuous
  let P:=fun y=>tensorMatrix (GC05.originalTensor x d S p es y)
  let T:=fun y=>tensorMatrix (chart872Tensor 𝓘(ℝ,E4) (incomingGlobalTensor x d S hn) j y)
  have sp:=tensorMatrix_contDiffOn _ U (GC05.original868_tensor_smooth x d S p hS es).contDiffOn
  have tc:=incoming882_actual_coefficients x d S hS hn (t q₀) et
  refine ⟨A,registered890_actual_four_metric inv op q₀ s hs j P T U O oU oO sp
    (fun y _=>GC05.original868_coeff_pos x d S p es y) (fun i k=>(tc.1 i k).mono subJ)
    (fun y hy=>tc.2 y (subJ hy)) source target A oA ua (fun _ h=>(Ain h).1)
    (fun _ h=>(Ain h).2) (fun _ h=>nO (an h)) (fun u hu v hv=>(pair u hu v hv).1) ?_ ?_⟩
  · intro u hu v hv
    have h:=(pair u hu v hv).2.1
    exact congrArg (fun t:ℝ=>t^2)
      ((congrArg ENNReal.toReal h.symm).trans (ENNReal.toReal_ofReal (gc887_intrinsic_nonneg P U u v)))
  · rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
    have h:=(pair u hu v hv).2.2
    exact congrArg (fun t:ℝ=>t^2)
      ((congrArg ENNReal.toReal h.symm).trans (ENNReal.toReal_ofReal (gc887_intrinsic_nonneg T O (E u) (E v))))
#print axioms incoming893_actual_four
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
