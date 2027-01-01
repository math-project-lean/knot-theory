import Outgoing911ActualChartDensityV4
import Outgoing914RegularBallSignV2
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



open SourceCapCoverChartReadback SourceActualCapCyclicCover
open SourceActualBallSmoothAtlas SourceActualBallSmoothInclusion SourceCapFilledChartEmbedding
open SourceCapHalfspaceModel SourceInteriorEuclideanCharts
open SourceCapBranchedTopology
local notation "Ih" => modelWithCornersEuclideanHalfSpace 4


open GC01 Native911
/-- On the actual regular sheet, convert the original oriented chart-transition
law into the sign of dπ in the ORIGINAL possibly axis-centred chart.
The sheet is supplied by the original off-divisor point, and never assumed
to be the source chart on which the seam was constructed. -/
theorem outgoing914_signed_projection (hn:0<n) (r:capInteriorOpen x d n hn)
  (e:GC03.Coord 4≃L[ℝ]E4) (z:GC03.Coord 4):
  letI:=capInteriorEuclideanChartedSpace x d n hn
  let _R:=outgoing870ChartPartial x d n hn r
  let j:=outgoing877CoordinateChart x d n hn r e
  let W:=fun v:E4=>(capBranchedProjection x d n (j (e.symm v))).val
  z∈j.source → j z∉range (capBranchInclusion x d n) →
   (∀s:capInteriorOpen x d n hn,
     let A:=sc02Chart x d n hn r
     let C:=sc02Chart x d n hn s
     let T:=A.symm.trans C
     (e z)∈T.source →
     0<sc02ChartSign x d n hn s (T (e z))*(fderiv ℝ T (e z)).det*sc02ChartSign x d n hn r (e z)) →
    -sc02ChartSign x d n hn r (e z)*(fderiv ℝ W (e z)).det<0 :=by
  letI:=capInteriorEuclideanChartedSpace x d n hn
  intro R j W hz off trans
  obtain ⟨s,a,hs,sv,ha,src,fg,bg,dt,dw,fac⟩:=outgoing914_every_original_regular x d n hn r e z hz off
  let A:=sc02Chart x d n hn r
  let C:=sc02Chart x d n hn s
  let T:=A.symm.trans C
  have eS:s=A.symm (e z):=hs
  have yr:e z∈R.target:=by
    have h:e z∈(outgoing870InverseChartPartial x d n hn r).source:=hz.2
    rwa [outgoing870_inverse_chart_source] at h
  have hit:e z∈A.target:=by
    have h:=R.map_target yr
    change R.symm (e z)∈(extChartAt 𝓘(ℝ,E4) r).source at h
    rw [extChartAt_source] at h
    have v:A (A.symm (e z))∈A.target:=A.map_source h
    have k:A (A.symm (e z))=e z:=R.right_inv yr
    exact k ▸ v
  have hcs:s∈C.source:=mem_chart_source E4 s
  have atom:A.symm (e z)∈C.source:=by rw [←eS];exact hcs
  have tr: e z∈T.source:=⟨hit,atom⟩
  have oriented:=trans s tr
  have eqval:T (e z)=C s:=by
    change C (A.symm (e z))=C s
    rw [←eS]
  have pi0:W (e z)=(capBranchedProjection x d n s.val).val:=by
    change (capBranchedProjection x d n (j (e.symm (e z)))).val=_
    rw [e.symm_apply_apply,sv]
  have haB := outgoing914_regular_sign_ball x d n hn s s a ha hcs
  let jb:ℝ:= (fderiv ℝ (actualBallAmbientChart (capCoverBallProjection x d n a)).ambient (W (e z))).det
  have jpos:0<sc02ChartSign x d n hn s (T (e z))*jb:=by
    have eqJ:jb=actualBallChartJacobian (capCoverBallProjection x d n a) (capBranchedProjection x d n s.val).val:=by
      unfold jb
      rw [pi0];rfl
    rw [eqJ,eqval]
    change -(sc02ChartSign x d n hn s (C s)) * actualBallChartJacobian (capCoverBallProjection x d n a) (capBranchedProjection x d n s.val).val <0 at haB
    rw [neg_mul,neg_lt_zero] at haB
    exact haB
  let detπ:ℝ:=(fderiv ℝ W (e z)).det
  change 0<sc02ChartSign x d n hn s (T (e z))*(fderiv ℝ T (e z)).det*sc02ChartSign x d n hn r (e z) at oriented
  have eqD:(fderiv ℝ T (e z)).det=jb*detπ:=fac
  rw [eqD] at oriented
  have total:0<(sc02ChartSign x d n hn s (T (e z))*jb)*(sc02ChartSign x d n hn r (e z)*detπ):=by
    convert oriented using 1
    ring
  have positive:= (mul_pos_iff_of_pos_left jpos).mp total
  change -(sc02ChartSign x d n hn r (e z))*detπ < 0
  rw [neg_mul,neg_lt_zero];exact positive
#print axioms outgoing914_signed_projection
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
