import Outgoing922ActualSeamV2
import Outgoing921AllGermsV3
import Regular921CoordinateSourceV2
import Continuous913OriginalDensityV2
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry Geometry.GG02 Geometry.GG01 Geometry.GG13 Geometry.GG25Canonical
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
open SourceActualTwoCapActualPhysicalMeasure006

open SourceActualIncomingBallNative001 SourceActualIncomingMetricDeck001 SourceActualIncomingGlobalMetric001
open SourceActualIncomingNativeCapGauge001 SourceActualIncomingNativeDeckIsotropy001
open SourceActualIncomingNativeCapDescent001 SourceActualTwoCapPieceDiffeomorph001
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapBranchedTopology SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
open UniformSpace
local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
local instance : MeasurableSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (MeasurableSpace ↥(actualTwoCapComplementOpen x d S.completion))
local instance : BorelSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (BorelSpace ↥(actualTwoCapComplementOpen x d S.completion))
open SourceActualTwoCapDivisor001


open GG01 GG25Canonical GG13 GG13CoverNative ASDNormalConventions

open GC03 GC06
open Geometry.GP01 KnotHolonomy.Geometry Completion
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.FullContracts20261013 ASDGeometry
open Geometry.GG17 Geometry.GG13CoverNative Geometry.GG20 Geometry.GG24
set_option allowUnsafeReducibility true in
attribute [local reducible] IncomingNativeFilledSeam ActualOutgoingFilledSeam
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricRegularity
open SourceActualCapInteriorModel SourceActualCapInteriorMembership
set_option allowUnsafeReducibility true in
attribute [local reducible] punctBox axisPlane axisBox fullDisk
open Geometry.GG02 GC03 GC06

namespace Geometry.GG02
open GC03 GG01 GG25Canonical
open GG06 Native911
open KnotHolonomy.FullContracts20261013.ASDAdjoint
open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm

theorem outgoing930_full_positive (hn:0<n) (p:Completion.Surface d.disk) (a:axisPlane) {δ r:ℝ}
 {U W:Set (ActualOutgoingFilledSeam x d n)} (hd:δ≤r)
 {E:punctBox (a:=a) (R:=r) ≃ₜ U} {F:punctBox (a:=a) (R:=δ) ≃ₜ W}
 (L:C(axisBox a δ,ActualOutgoingFilledSeam x d n)) (emb:IsOpenEmbedding (fun q=>(L q).val.2))
 (inv:Original829InverseData hd U W E F L (fun z:ActualOutgoingFilledSeam x d n=>z.val.2) (range (capBranchInclusion x d n)))
 (post:∀q,originalCollarAmbient x d S.completion true (L q).val.1=uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q))
 (src:∀q:axisBox a δ,originalBoxPos q∈uniformizingSource S.completion n (S.atlas.charts p).chart)
 (orig:∀v:punctBox (a:=a) (R:=r),origPunctPos v∈OffAxisSource (G:=S.completion) n (S.atlas.charts p).chart)
 (q₀:axisBox a δ) (Fs Gs:Coord 4→Coord 4→ℝ) (A:Set (Coord 4)) :
 let e:=original891TargetFrame
 let s:=fun q:axisBox a δ=>e.symm (originalBoxPos q)
 let hs:=e.symm.toHomeomorph.isOpenEmbedding.comp (original786_fullBox_openEmbedding a δ)
 let t:=fun q:axisBox a δ=>(L q).val.2
 let rc:=outgoing865SameInteriorLift x d n hn L q₀
 let j:=outgoing877CoordinateChart x d n hn rc e
 let P:=coordinate880Partial q₀ s hs t emb j
 let wS:=fun v=>normalAmbientOrientationCoefficient S.completion (S.atlas.charts p).chart (normalUniformizingCoordinates n (e v))
 let wT:=fun v=> -sc02ChartSign x d n hn rc (e v)
 Four890PhysicalCoordinates j (range (capBranchInclusion x d n)) P Fs Gs A (s q₀) →
 ContinuousOn (calibrated904 P wS wT) A ∧
 (∀y∈A,0<calibrated904 P wS wT y ∧
 calibrated904 P.symm wT wS (P y)=(calibrated904 P wS wT y)⁻¹ ∧
 0<calibrated904 P.symm wT wS (P y)) :=by
 intro e s hs t rc j P wS wT packet
 obtain ⟨k,_,germs⟩:=outgoing921_fixed_chart_all_germs x d n S hn p a δ L emb post q₀ e e
 have toS:MapsTo e A (uniformizingSource S.completion n (S.atlas.charts p).chart):=by
   intro y hy
   obtain ⟨q,eq,_,_,_,_⟩:=germs y (packet.2.2.1 hy)
   exact eq ▸ src q
 have toT:MapsTo P A j.source:=by
   intro y hy
   exact ((coordinate880_target_iff q₀ s hs t emb j (P y)).mp (P.map_source (packet.2.2.1 hy))).1
 have subT:P '' A⊆j.source:=by rintro _ ⟨y,hy,rfl⟩;exact toT hy
 have cs:=source910_cover_evaluated_density S.completion n (S.atlas.charts p).chart
 have ct:=outgoing911_minus_density x d n hn rc e
 refine registered913_continuous_density inv emb q₀ s hs j Fs Gs A wS wT packet
   (cs.1.comp e.continuous.continuousOn toS) (ct.1.mono subT)
   (fun y hy=>cs.2 _ (toS hy)) (fun y hy=>ct.2 _ (subT hy)) ?_
 intro y hy reg
 obtain ⟨q,_,_,_,phy,same⟩:=germs y (packet.2.2.1 hy)
 obtain ⟨_,_,_,_,_,hz⟩:=registered921_coordinate_regular_source x d n S hd inv emb p orig q₀ e j y (packet.2.2.1 hy) reg
 have data : e y∈uniformizingSource S.completion n (S.atlas.charts p).chart ∧ normalProjection (e y)≠0 :=by
   rw [GG13.actualOffAxisSource_eq] at hz
   exact hz
 have hp: DifferentiableAt ℝ (P:Coord 4→Coord 4) y:=
   (packet.2.2.2.1.contDiffAt (packet.1.mem_nhds hy)).differentiableAt (by simp)
 exact outgoing922_regular_at_actual_germs x d n S hn p rc P y hp (toT hy) reg
   (toS hy) data.2 hz k same phy
#print axioms outgoing930_full_positive
end Geometry.GG02
end KnotHolonomy.ContractRevision20261117.SourceForward0306
