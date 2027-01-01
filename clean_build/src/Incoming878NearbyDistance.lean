import Incoming878OfRealDistance
import Incoming878ChartOpen

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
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

theorem incoming878_same_window_nearby_distances (hn:0<n) (hS:S.GeometryConditions)
 {a:axisPlane} {δ:ℝ} (L:C(axisBox a δ,IncomingNativeFilledSeam x d n))
 (q:axisBox a δ) (e:Coord 4≃L[ℝ]E4) (O:Set (Coord 4)) (op:IsOpen O)
 (hc:e.symm (incoming773LiftPoint x d n (L q)).val∈O)
 (sub:O⊆(incoming872CoordinateChart (incoming773LiftPoint x d n (L q)) e).source)
 (inside:(incoming872CoordinateChart (incoming773LiftPoint x d n (L q)) e) '' O ⊆
  range (fun z=>incoming773LiftPoint x d n (L z))) :
 let center:=incoming773LiftPoint x d n (L q)
 let j:=incoming872CoordinateChart center e
 let G:=incomingGlobalTensor x d S hn
 let T:=fun y=>tensorMatrix (chart872Tensor 𝓘(ℝ,E4) G j y)
 ∃N:Set (Coord 4),IsOpen N ∧ e.symm center.val∈N ∧ N⊆O ∧
 ∀u∈N,∀v∈N,
 ENNReal.ofReal (intrinsicBoxDistance T O u v)=
 ambientIntrinsic 𝓘(ℝ,E4) G (range (fun z=>incoming773LiftPoint x d n (L z))) (j u) (j v) := by
 intro center j G T
 let B:=range (fun z=>incoming773LiftPoint x d n (L z))
 let U:=j '' O
 have ou:IsOpen U:=incoming878_coordinate_image_open center e O op sub
 have cu:center∈U:=⟨e.symm center.val,hc,incoming878_coordinate_center center e⟩
 obtain ⟨V,ov,cv,vu,eq⟩:=incoming873_actual_nearby_all_pairs x d n S hn hS center U ou cu
 letI:LocallyCompactSpace incomingCapBall:=incomingCapBall.isOpen.locallyCompactSpace
 obtain ⟨W,ow,cw,wu,small⟩:=relative819_small_diameter 𝓘(ℝ,E4) G
  (incomingGlobalTensor_positive x d S hn)
  (incomingGlobalTensor_quadratic_smooth x d S hS hn).continuous U ou center cu 1 (by norm_num)
 have jc:j (e.symm center.val)=center:=incoming878_coordinate_center center e
 have ct:ContinuousAt j (e.symm center.val):=
  j.continuousOn.continuousAt (j.open_source.mem_nhds (sub hc))
 have near:O ∩ j ⁻¹' (V∩W)∈𝓝 (e.symm center.val):=
  inter_mem (op.mem_nhds hc) (ct.preimage_mem_nhds (by rw [jc];exact (ov.inter ow).mem_nhds ⟨cv,cw⟩))
 obtain ⟨N,ns,oN,cn⟩:=mem_nhds_iff.mp near
 refine ⟨N,oN,cn,fun y hy=>(ns hy).1,?_⟩
 intro u hu v hv
 have us:=ns hu
 have vs:=ns hv
 obtain ⟨l,hl⟩:=iInf_lt_iff.mp (small (j u) us.2.2 (j v) vs.2.2)
 have ne:∃l,ambientPathLength 𝓘(ℝ,E4) G U (j u) (j v) l:=⟨l.val,l.property⟩
 exact (incoming878_ofReal_actual_distance x d n S hn center e O sub u v us.1 vs.1 ne).trans
  (eq B inside (j u) us.2.1 (j v) vs.2.1).1.symm
#print axioms incoming878_same_window_nearby_distances
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
