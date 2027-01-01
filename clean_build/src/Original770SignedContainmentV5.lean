import Original770BranchNeighborhoodV2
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
open GG01 GG25Canonical ASDNormalConventions
open SourceCapBranchedTopology SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel SourceActualCapContractibleCharts
set_option maxHeartbeats 2500000
set_option allowUnsafeReducibility true in
attribute [local reducible] ActualOutgoingFilledSeam punctBox axisPlane axisBox fullDisk
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology

/-- An actual signed E has a genuine branch limit. Every neighborhood of that point
contains a sufficiently small original punctured coordinate box. -/
theorem outgoing770_signed_near_axis_in_full_neighborhood
    (hn : 0<n) (p : Completion.Surface d.disk) (a : axisPlane)
    (ha : a.val∈(S.atlas.charts p).chart.chart.source)
    (hp : (S.atlas.charts p).chart.chart a.val∈range (originalCollarAmbient x d S.completion true))
    (r : ℝ) (U : Set (ActualOutgoingFilledSeam x d n))
    (E : punctBox (a:=a) (R:=r) ≃ₜ U)
    (post : ∀ q,originalCollarAmbient x d S.completion true (E q).val.val.1 =
      uniformizingMap S.completion n (S.atlas.charts p).chart (origPunctPos q)) :
    ∃ c : CapSurface x, ∃ b : CapFilledCarrier x d n,
      b∈range (capFullChartMap x d n c) ∧ b∈range (capBranchInclusion x d n) ∧
      ∀ Q : Set (CapFilledCarrier x d n), IsOpen Q → b∈Q →
      ∃ δ : ℝ,0<δ ∧ ∀ q : punctBox (a:=a) (R:=r),
        dist q.1.val a<δ → ‖q.2.val‖<δ → (E q).val.val.2∈Q := by
  obtain ⟨R,hR,c,k,L,H⟩ := actualOutgoingFilledNative x d S.completion (S.atlas.charts p).chart n hn a ha hp
  let q0 : axisBox a R := (⟨a,Metric.mem_ball_self hR⟩,⟨0,by simpa using hR⟩)
  let b := capFullChartMap x d n c (L q0)
  have hz : (L q0).2.val=0 := (H q0).2.2.2.mpr rfl
  have hb : b=capBranchInclusion x d n (L q0).1.val := by
    simp only [b,capFullChartMap,dite_eq_left hz]
  refine ⟨c,b,mem_range_self _,⟨(L q0).1.val,hb.symm⟩,?_⟩
  intro Q hQ hqb
  obtain ⟨V,hV,hv,sub⟩ := original770_branch_neighborhood x d n hn (L q0).1.val Q hQ (hb ▸ hqb)
  have cb : Continuous (fun q : axisBox a R=>capBranchedProjection x d n (capFullChartMap x d n c (L q))) :=
    (capBranchedProjection_continuous x d n).comp ((capFullChartMap_continuous x d n c).comp L.continuous)
  have hv0 : capBranchedProjection x d n (capFullChartMap x d n c (L q0))∈V := by
    change capBranchedProjection x d n b∈V
    rw [hb]
    exact hv
  obtain ⟨δ,hδ,bd⟩ := Metric.mem_nhds_iff.mp (cb.continuousAt.preimage_mem_nhds (hV.mem_nhds hv0))
  refine ⟨min R δ,lt_min hR hδ,?_⟩
  intro q hqa hqn
  let w : axisBox a R := (⟨q.1.val,lt_of_lt_of_le hqa (min_le_left _ _)⟩,
    ⟨q.2.val,by simpa only [Metric.mem_ball,dist_zero_right] using lt_of_lt_of_le hqn (min_le_left R δ)⟩)
  have dw : dist w q0<δ := by
    change max (dist q.1.val a) (dist q.2.val 0)<δ
    rw [max_lt_iff,dist_zero_right]
    exact ⟨lt_of_lt_of_le hqa (min_le_right _ _),lt_of_lt_of_le hqn (min_le_right R δ)⟩
  have pw : (E q).val.val.1=k (boxPower n w) :=
    (originalCollar_embedding x d S.completion true).injective ((post q).trans (H w).2.1.symm)
  apply sub
  change capBranchedProjection x d n (E q).val.val.2∈V
  have proj : capBranchedProjection x d n (E q).val.val.2=capOrdinaryBall x d (E q).val.val.1 :=
    Subtype.ext (E q).val.property
  rw [proj,pw,←(H w).2.2.1]
  exact bd dw
#print axioms outgoing770_signed_near_axis_in_full_neighborhood
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
