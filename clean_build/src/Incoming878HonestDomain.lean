import Incoming878NearbyDistance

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

theorem incoming878_exists_honest_domain
 {a:axisPlane} {δ:ℝ} (L:C(axisBox a δ,IncomingNativeFilledSeam x d n))
 (emb:IsOpenEmbedding (fun z=>incoming773LiftPoint x d n (L z)))
 (q:axisBox a δ) (e:Coord 4≃L[ℝ]E4) :
 let center:=incoming773LiftPoint x d n (L q)
 let j:=incoming872CoordinateChart center e
 ∃O:Set (Coord 4),IsOpen O ∧ e.symm center.val∈O ∧ O⊆j.source ∧
 j '' O ⊆ range (fun z=>incoming773LiftPoint x d n (L z)) := by
 intro center j
 let B:=range (fun z=>incoming773LiftPoint x d n (L z))
 have ob:IsOpen B:=emb.isOpen_range
 have cb:center∈B:=⟨q,rfl⟩
 have cs:e.symm center.val∈j.source := by
  refine ⟨mem_univ _,?_⟩
  rw [(incoming863_chart_geometry center).1]
  change e (e.symm center.val)∈(incomingCapBall:Set E4)
  rw [e.apply_symm_apply]
  exact center.property
 have jc:j (e.symm center.val)=center:=incoming878_coordinate_center center e
 have ct:ContinuousAt j (e.symm center.val):=j.continuousOn.continuousAt (j.open_source.mem_nhds cs)
 have near:j.source ∩ j ⁻¹' B∈𝓝 (e.symm center.val):=
  inter_mem (j.open_source.mem_nhds cs) (ct.preimage_mem_nhds (by rw [jc];exact ob.mem_nhds cb))
 obtain ⟨O,os,oO,co⟩:=mem_nhds_iff.mp near
 refine ⟨O,oO,co,fun z hz=>(os hz).1,?_⟩
 rintro _ ⟨z,hz,rfl⟩
 exact (os hz).2
#print axioms incoming878_exists_honest_domain
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
