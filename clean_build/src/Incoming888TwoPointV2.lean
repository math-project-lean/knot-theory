import Open888SynchronizedV2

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
theorem incoming888_two_point_same_domains (hn : 0<n) (hS : S.GeometryConditions)
    (p : Completion.Surface d.disk) {a : axisPlane} {δ : ℝ}
    (L : C(axisBox a δ,IncomingNativeFilledSeam x d n))
    (op : IsOpenEmbedding (fun q => incoming773LiftPoint x d n (L q)))
    (distlaw : ∀ q r : axisBox a δ,
      ambientIntrinsic 𝓘(ℝ,Model 4)
        (actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p))
        (range (originalBoxPos (a:=a) (R:=δ))) (originalBoxPos q) (originalBoxPos r) =
      ambientIntrinsic 𝓘(ℝ,E4) (incomingGlobalTensor x d S hn)
        (range (fun z => incoming773LiftPoint x d n (L z)))
        (incoming773LiftPoint x d n (L q)) (incoming773LiftPoint x d n (L r)))
    (q₀ : axisBox a δ) (es : Coord 4 ≃L[ℝ] Model 4) (et : Coord 4 ≃L[ℝ] E4)
    (O : Set (Coord 4)) (oO : IsOpen O)
    (hc : et.symm (incoming773LiftPoint x d n (L q₀)).val ∈ O)
    (sub : O ⊆ (incoming872CoordinateChart (incoming773LiftPoint x d n (L q₀)) et).source)
    (inside : (incoming872CoordinateChart (incoming773LiftPoint x d n (L q₀)) et) '' O ⊆
      range (fun z => incoming773LiftPoint x d n (L z))) :
    let U := es ⁻¹' range (originalBoxPos (a:=a) (R:=δ))
    let s := fun q : axisBox a δ => es.symm (originalBoxPos q)
    let hs := es.symm.toHomeomorph.isOpenEmbedding.comp (original786_fullBox_openEmbedding a δ)
    let t := fun q => incoming773LiftPoint x d n (L q)
    let j := incoming872CoordinateChart (t q₀) et
    let P := coordinate880Partial q₀ s hs t op j
    let TS := fun y => tensorMatrix (GC05.originalTensor x d S p es y)
    let TT := fun y => tensorMatrix (chart872Tensor 𝓘(ℝ,E4) (incomingGlobalTensor x d S hn) j y)
    ∃ N : Set (Coord 4),IsOpen N ∧ et.symm (t q₀).val ∈ N ∧ N⊆O ∧
    ∃ A : Set (Coord 4),IsOpen A ∧ s q₀∈A ∧ A⊆U∩P.source ∧ MapsTo P A N ∧
      ∀ u∈A,∀ v∈A,
        intrinsicBoxDistance TT O (P u) (P v)=intrinsicBoxDistance TS U u v ∧
        ENNReal.ofReal (intrinsicBoxDistance TS U u v)=
          ambientIntrinsic 𝓘(ℝ,Model 4)
            (actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p))
            (range (originalBoxPos (a:=a) (R:=δ))) (es u) (es v) ∧
        ENNReal.ofReal (intrinsicBoxDistance TT O (P u) (P v))=
          ambientIntrinsic 𝓘(ℝ,E4) (incomingGlobalTensor x d S hn) (range t) (j (P u)) (j (P v)) := by
  intro U s hs t j P TS TT
  have oU : IsOpen U := (original786_fullBox_openEmbedding a δ).isOpen_range.preimage es.continuous
  have cU : s q₀ ∈ U := by
    change es (es.symm (originalBoxPos q₀)) ∈ range (originalBoxPos (a:=a) (R:=δ))
    rw [es.apply_symm_apply]
    exact ⟨q₀,rfl⟩
  obtain ⟨V,oV,cV,vU,sourceLaw⟩ := source887_same_O_two_point x d S p es hS U oU (s q₀) cU
  obtain ⟨N,oN,cN,nO,targetLaw⟩ := incoming878_same_window_nearby_distances x d n S hn hS L q₀ et O oO hc sub inside
  have jc : j (et.symm (t q₀).val)=t q₀ := incoming878_coordinate_center (t q₀) et
  have jm : t q₀ ∈ j.target := jc ▸ j.map_source (sub hc)
  have cinv : j.symm (t q₀)=et.symm (t q₀).val := by
    exact (congrArg j.symm jc.symm).trans (j.left_inv (sub hc))
  obtain ⟨ps,pv,_,_⟩ := coordinate880_forward_readback q₀ s hs t op j q₀ jm
  have pn : P (s q₀)∈N := by rw [pv,cinv]; exact cN
  obtain ⟨A,oA,cA,av,an⟩ := open888_synchronized P (s q₀) ps V N oV cV oN pn
  have au : A⊆U∩P.source := fun y hy => ⟨vU (av hy).1,(av hy).2⟩
  have domain : es '' U=range (originalBoxPos (a:=a) (R:=δ)) := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩; exact hz
    · intro hy
      exact ⟨es.symm y,by simpa only [U,mem_preimage,es.apply_symm_apply] using hy,es.apply_symm_apply y⟩
  refine ⟨N,oN,cN,nO,A,oA,cA,au,an,?_⟩
  intro u hu v hv
  obtain ⟨q,eq,qt⟩ := (coordinate880_source_iff q₀ s hs t op j u).mp (au hu).2
  obtain ⟨r,er,rt⟩ := (coordinate880_source_iff q₀ s hs t op j v).mp (au hv).2
  have eu : es u=originalBoxPos q := by simpa only [s,es.apply_symm_apply] using (congrArg es eq).symm
  have ev : es v=originalBoxPos r := by simpa only [s,es.apply_symm_apply] using (congrArg es er).symm
  have ju : j (P u)=t q := by
    rw [←eq,(coordinate880_forward_readback q₀ s hs t op j q qt).2.1,j.right_inv qt]
  have jv : j (P v)=t r := by
    rw [←er,(coordinate880_forward_readback q₀ s hs t op j r rt).2.1,j.right_inv rt]
  have src := sourceLaw u (av hu).1 v (av hv).1
  rw [domain] at src
  have tgt := targetLaw (P u) (an hu) (P v) (an hv)
  have phys : ambientIntrinsic 𝓘(ℝ,Model 4)
      (actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p))
      (range (originalBoxPos (a:=a) (R:=δ))) (es u) (es v) =
      ambientIntrinsic 𝓘(ℝ,E4) (incomingGlobalTensor x d S hn) (range t) (j (P u)) (j (P v)) := by
    rw [eu,ev,ju,jv]
    exact distlaw q r
  exact ⟨gc887_intrinsic_ofReal_injective TT O (P u) (P v) TS U u v (tgt.trans (phys.symm.trans src)),src.symm,tgt⟩
#print axioms incoming888_two_point_same_domains
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
