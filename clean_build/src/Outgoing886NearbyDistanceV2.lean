import Outgoing886OfRealDistance
import Outgoing877TargetCenter
set_option allowUnsafeReducibility true in
attribute [local reducible] KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.ActualOutgoingFilledSeam KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.punctBox KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.axisPlane
set_option warn.classDefReducibility false in
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.incomingNativeSeamTopology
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
attribute [local reducible] axisBox fullDisk
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff



open GC03 GC06 Filter

theorem outgoing886_nearby_distance (hn:0<n) (k:Circle)
 (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ] E4→L[ℝ]ℝ)
 (σ:Measure (CapFilledCarrier x d n)) (ν:Measure ClosedBall4)
 (W0:TopologicalSpace.Opens (CapFilledCarrier x d n)) (V0:TopologicalSpace.Opens ClosedBall4)
 (phys:ActualOutgoingPhysicalTuple x d n S hn k g σ ν W0 V0)
 (r:capInteriorOpen x d n hn) (e:Coord 4≃L[ℝ]E4)
 (B:Set (CapFilledCarrier x d n)) (ob:IsOpen B) (cb:r.val∈B):
 letI:=capFilledChartedSpace x d n hn
 letI:=capFilledIsManifold x d n hn
 let j:=outgoing877CoordinateChart x d n hn r e
 let O:=outgoing877ChartWindow x d n hn r e B
 let T:=fun y=>tensorMatrix (chart872Tensor (𝓡∂4) g j y)
 IsOpen O ∧ ∃N:Set (Coord 4),IsOpen N ∧ j.symm r.val∈N ∧ N⊆O ∧
 ∀u∈N,∀v∈N,
 ENNReal.ofReal (intrinsicBoxDistance T O u v)=ambientIntrinsic (𝓡∂4) g B (j u) (j v) :=by
 letI:=capFilledChartedSpace x d n hn
 letI:=capFilledIsManifold x d n hn
 letI:CompactSpace (CapFilledCarrier x d n):=capFilled_compactSpace x d n hn
 letI:T2Space (CapFilledCarrier x d n):=capFilled_t2Space x d n
 intro j O T
 have rt:r.val∈j.target:=outgoing877_chart_center_mem x d n hn r e
 have cs:j.symm r.val∈j.source:=j.map_target rt
 have jc:j (j.symm r.val)=r.val:=j.right_inv rt
 have co:j.symm r.val∈O:=⟨cs,by change j (j.symm r.val)∈B;rw [jc];exact cb⟩
 have op:IsOpen O:=by
   apply isOpen_iff_mem_nhds.mpr
   intro y hy
   exact inter_mem (j.open_source.mem_nhds hy.1)
     ((j.continuousOn.continuousAt (j.open_source.mem_nhds hy.1)).preimage_mem_nhds (ob.mem_nhds hy.2))
 let U:=range (outgoing870Coordinate x d n hn r) ∩ B
 have ou:IsOpen U:=(outgoing874_coordinate_open_range x d n hn r).inter ob
 have cu:r.val∈U:=⟨⟨outgoing870CoordinateCenter x d n hn r,outgoing870_coordinate_center x d n hn r⟩,cb⟩
 obtain ⟨V,ov,cv,vu,eq⟩:=outgoing874_actual_nearby_all_pairs x d n S hn k g σ ν W0 V0 phys r.val U ou cu
 obtain ⟨W,ow,cw,wu,small⟩:=relative819_small_diameter (𝓡∂4) g
   phys.2.1 phys.2.2.1.continuous U ou r.val cu 1 (by norm_num)
 have ct:ContinuousAt j (j.symm r.val):=j.continuousOn.continuousAt (j.open_source.mem_nhds cs)
 have near:O ∩ j ⁻¹' (V∩W)∈𝓝 (j.symm r.val):=
   inter_mem (op.mem_nhds co) (ct.preimage_mem_nhds (by rw [jc];exact (ov.inter ow).mem_nhds ⟨cv,cw⟩))
 obtain ⟨N,ns,oN,cn⟩:=mem_nhds_iff.mp near
 refine ⟨op,N,oN,cn,fun y hy=>(ns hy).1,?_⟩
 intro u hu v hv
 have us:=ns hu
 have vs:=ns hv
 obtain ⟨l,hl⟩:=iInf_lt_iff.mp (small (j u) us.2.2 (j v) vs.2.2)
 have ne:∃l,ambientPathLength (𝓡∂4) g U (j u) (j v) l:=⟨l.val,l.property⟩
 exact (outgoing886_ofReal_actual_distance x d n hn r e g B u v us.1 vs.1 ne).trans
   (eq B (fun _ h=>h.2) (j u) us.2.1 (j v) vs.2.1).1.symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
