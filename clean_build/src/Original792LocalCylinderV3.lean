import Original792CapComponentV2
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
attribute [local reducible] ActualOutgoingFilledSeam punctBox axisPlane axisBox fullDisk
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology

def box792_coordinates {a : axisPlane} {ρ : ℝ} (q : axisBox a ρ) : axisPlane×E2 := (q.1.val,q.2.val)
theorem box792_coordinates_openEmbedding (a : axisPlane) (ρ : ℝ) :
    IsOpenEmbedding (box792_coordinates (a:=a) (ρ:=ρ)) := by
  exact Metric.isOpen_ball.isOpenEmbedding_subtypeVal.prodMap
    (isOpen_lt continuous_norm continuous_const).isOpenEmbedding_subtypeVal

theorem box792_axis_local_cylinder {a : axisPlane} {ρ : ℝ}
    (A : Set (axisBox a ρ)) (hA : IsOpen A) (q : axisBox a ρ) (hq : q∈A) (hz : q.2.val=0) :
    ∃ ε : ℝ,0<ε ∧ ∃ J : C(axisBox q.1.val ε,axisBox a ρ),
      (∀ w,(J w).1.val=w.1.val ∧ (J w).2.val=w.2.val ∧ J w∈A) ∧
      ∃ w,J w=q := by
  have op := (box792_coordinates_openEmbedding a ρ).isOpenMap A hA
  obtain ⟨ε,he,bd⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds (mem_image_of_mem box792_coordinates hq))
  have fits (w : axisBox q.1.val ε) : (w.1.val,w.2.val)∈box792_coordinates '' A := by
    apply bd
    change max (dist w.1.val q.1.val) (dist w.2.val q.2.val)<ε
    rw [hz,dist_zero_right,max_lt_iff]
    exact ⟨w.1.property,w.2.property⟩
  have first (w : axisBox q.1.val ε) : w.1.val∈Metric.ball a ρ := by
    obtain ⟨v,hv,eq⟩ := fits w
    have e : v.1.val=w.1.val := congrArg Prod.fst eq
    rw [←e]
    exact v.1.property
  have second (w : axisBox q.1.val ε) : ‖w.2.val‖<ρ := by
    obtain ⟨v,hv,eq⟩ := fits w
    have e : v.2.val=w.2.val := congrArg Prod.snd eq
    rw [←e]
    exact v.2.property
  let J : C(axisBox q.1.val ε,axisBox a ρ) :=
    ⟨fun w=>(⟨w.1.val,first w⟩,⟨w.2.val,second w⟩),
      ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
        ((continuous_subtype_val.comp continuous_snd).subtype_mk _)⟩
  refine ⟨ε,he,J,?_,?_⟩
  · intro w
    refine ⟨rfl,rfl,?_⟩
    obtain ⟨v,hv,eq⟩ := fits w
    have ej : J w=v := Prod.ext (Subtype.ext (congrArg Prod.fst eq).symm)
      (Subtype.ext (congrArg Prod.snd eq).symm)
    exact ej.symm ▸ hv
  · refine ⟨(⟨q.1.val,Metric.mem_ball_self he⟩,⟨0,by simpa using he⟩),?_⟩
    exact Prod.ext rfl (Subtype.ext hz.symm)

theorem box792_local_inclusion_positive {a b : axisPlane} {ρ ε : ℝ}
    (J : axisBox b ε→axisBox a ρ)
    (coord : ∀ w,(J w).1.val=w.1.val ∧ (J w).2.val=w.2.val) (n : ℕ) (w : axisBox b ε) :
    J (full779_positive n w)=full779_positive n (J w) := by
  by_cases hw : w.2.val=0
  · have hj : (J w).2.val=0 := (coord w).2.trans hw
    rw [full779_positive,dite_eq_left hw,full779_positive,dite_eq_left hj]
  · have hj : (J w).2.val≠0 := by rwa [(coord w).2]
    apply Prod.ext
    · apply Subtype.ext
      rw [(coord (full779_positive n w)).1]
      simp only [full779_positive,dite_eq_right hw,dite_eq_right hj,origPositive]
      exact (coord w).1.symm
    · apply Subtype.ext
      rw [(coord (full779_positive n w)).2]
      simp only [full779_positive,dite_eq_right hw,dite_eq_right hj,capDiskIncl,origPositive]
      exact congrArg (fun v=>SourceActualCapNativeCoverTransition.nativeNormalRotation (SourceFiniteFourier.deckRoot n) v) (coord w).2.symm
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
