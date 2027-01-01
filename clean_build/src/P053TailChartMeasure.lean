import P053TailMetricDensity
import P053CylinderChartMeasure
import P053PullbackChartMeasure
import P053AuxiliaryTailMeasure

/-! The original short-tail measure and the unchanged raw cylinder Gram
supply the actual full native tail-chart measure identities. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096
open Set Function Topology MeasureTheory Manifold
open scoped Topology Manifold ContDiff ENNReal
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053CapChartMeasure
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open Geometry.GG41 Geometry.GG41Original Geometry.GG41Product
open Geometry.GG41IncomingMeasure Geometry.GG41OutgoingPhysicalMeasure
open P037ActualNative P037OpenPartial P037IncomingAuxiliary
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (G : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions)
local instance : MeasurableSpace UnitS3 := borel _
local instance : BorelSpace UnitS3 := ⟨rfl⟩
local instance : MeasurableSpace (OutgoingBoundary x d n) := borel _
local instance : BorelSpace (OutgoingBoundary x d n) := ⟨rfl⟩
local instance : MeasurableSpace (ActualIncomingNativeCap x d) := borel _
local instance : BorelSpace (ActualIncomingNativeCap x d) := ⟨rfl⟩
local instance : MeasurableSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) := borel _
local instance : BorelSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) := ⟨rfl⟩
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ (OutgoingBoundary x d n) :=
  outgoingBoundary_smoothAtlas x d n (NeZero.pos n)

theorem incoming_cylinder_inverse_map (ia : IncomingChartIndex × ℝ) :
    Measure.map (incomingCylinderChartE4 ia).symm
      ((volume.withDensity (fun z => ENNReal.ofReal
        (I06956.metricDensity (P037CylinderMetric.incomingCylinder x d n hn S hS) ia z))).restrict
        (incomingCylinderChartE4 ia).target) =
      ((incomingBoundaryMeasure x d S hS hn).prod (volume : Measure ℝ)).restrict
        (incomingCylinderChartE4 ia).source := by
  let c := incomingCylinderChartE4 ia
  rw [restrict_withDensity c.open_target.measurableSet]
  have h := P053CylinderMeasure.incoming_nativeChart_measure x d n hn S hS ia
  change Measure.map c.symm ((volume.restrict c.target).withDensity
    (fun z => ENNReal.ofReal (((1:ℕ):ℝ)⁻¹ * I06956.metricDensity
      (P037CylinderMetric.incomingCylinder x d n hn S hS) ia z))) =
    ((incomingBoundaryMeasure x d S hS hn).prod (volume : Measure ℝ)).restrict
      (c.symm '' c.target) at h
  simp only [Nat.cast_one,inv_one,one_mul] at h
  have hi : c.symm '' c.target = c.source := c.symm.toOpenPartialHomeomorph.image_source_eq_target
  exact h.trans (congrArg (fun T => ((incomingBoundaryMeasure x d S hS hn).prod (volume : Measure ℝ)).restrict T) hi)

theorem outgoing_cylinder_inverse_map (ia : OutgoingChartIndex x d n hn × ℝ) :
    Measure.map (outgoingCylinderChartE4 x d n hn ia).symm
      ((volume.withDensity (fun z => ENNReal.ofReal
        (I06956.metricDensity (P037CylinderMetric.outgoingCylinder x d n hn S anchor G) ia z))).restrict
        (outgoingCylinderChartE4 x d n hn ia).target) =
      ((sameOutgoingBoundaryMeasure x d n S hn anchor G).prod (volume : Measure ℝ)).restrict
        (outgoingCylinderChartE4 x d n hn ia).source := by
  let c := outgoingCylinderChartE4 x d n hn ia
  rw [restrict_withDensity c.open_target.measurableSet]
  have h := P053CylinderMeasure.outgoing_nativeChart_measure x d n hn S anchor G ia
  change Measure.map c.symm ((volume.restrict c.target).withDensity
    (fun z => ENNReal.ofReal (((1:ℕ):ℝ)⁻¹ * I06956.metricDensity
      (P037CylinderMetric.outgoingCylinder x d n hn S anchor G) ia z))) =
    ((sameOutgoingBoundaryMeasure x d n S hn anchor G).prod (volume : Measure ℝ)).restrict
      (c.symm '' c.target) at h
  simp only [Nat.cast_one,inv_one,one_mul] at h
  have hi : c.symm '' c.target = c.source := c.symm.toOpenPartialHomeomorph.image_source_eq_target
  exact h.trans (congrArg (fun T => ((sameOutgoingBoundaryMeasure x d n S hn anchor G).prod (volume : Measure ℝ)).restrict T) hi)

theorem incoming_tail_atlas_measure (ia : IncomingChartIndex × ℝ) :
    let A := P037IncomingShort.nativeAtlas x d G.gamma G.gamma_pos G.gamma_lt_width.le
    Measure.map (A.projection (.inr ia))
      (P053.NativeChartMeasure.coordinateMeasure A (.inr ia)
        (fun z => (A.order (.inr ia) : ℝ)⁻¹ *
          I06956.metricDensity (P037IncomingMetric.nativeMetric x d n hn S anchor G hS) (.inr ia) z)) =
      (P037IncomingMeasure.nativeMeasure x d n hn S hS).restrict
        (A.projection (.inr ia) '' A.domain (.inr ia)) := by
  let c := (incomingCylinderChartE4 ia).toOpenPartialHomeomorph
  let f := (P037IncomingShort.tailChart x d G.gamma G.gamma_pos ia).toOpenPartialHomeomorph
  let j := P053.SignedTailMeasure.real (Y := UnitS3) (Ioi (-G.gamma))
  have hj : IsOpenEmbedding j := IsOpenEmbedding.id.prodMap
    (P037IncomingShort.shortTime G.gamma).isOpen.isOpenEmbedding_subtypeVal
  have hs : f.source = j ⁻¹' c.source := by
    change (P037IncomingShort.tailInclusionDiffeomorph x d G.gamma G.gamma_pos).source ∩
      (P037IncomingShort.tailInclusionDiffeomorph x d G.gamma G.gamma_pos) ⁻¹'
        (P037IncomingGeometry.tailChart x d ia).source = _
    rw [P037IncomingShort.tailInclusionDiffeomorph_source x d G.gamma G.gamma_pos G.gamma_lt_width.le,
      univ_inter,P037IncomingGeometry.tailChart_source]
    ext q
    change ((P037IncomingShort.tailInclusionDiffeomorph x d G.gamma G.gamma_pos q).1,
      (P037IncomingShort.tailInclusionDiffeomorph x d G.gamma G.gamma_pos q).2.val) ∈ c.source ↔ _
    rw [P037IncomingShort.tailInclusionDiffeomorph_value x d G.gamma G.gamma_pos G.gamma_lt_width.le]
    rfl
  have hv : ∀ q, f q = c (j q) := by
    intro q
    change P037IncomingGeometry.tailChart x d ia
      (P037IncomingShort.tailInclusionDiffeomorph x d G.gamma G.gamma_pos q) = _
    rw [P037IncomingShort.tailInclusionDiffeomorph_value x d G.gamma G.gamma_pos G.gamma_lt_width.le]
    rfl
  let mu := (incomingBoundaryMeasure x d S hS hn).prod (volume : Measure ℝ)
  let lam := volume.withDensity (fun z => ENNReal.ofReal
    (I06956.metricDensity (P037CylinderMetric.incomingCylinder x d n hn S hS) ia z))
  have hm := P053.PullbackChartMeasure.map_inverse_pullback f c j hj hs hv mu lam
    (incoming_cylinder_inverse_map x d n hn S hS ia)
  let post := P037IncomingShort.shortTailPoint x d G.gamma G.gamma_lt_width.le
  have hp := P037IncomingShort.shortTailPoint_isOpenEmbedding x d G.gamma G.gamma_lt_width.le
  let e := f.lift_openEmbedding hp
  have he := P053.LiftedChartMeasure.map_inverse_lift f post hp
    (Measure.comap j mu) (P037IncomingMeasure.nativeMeasure x d n hn S hS) lam
    (incoming_short_tail_measure x d n hn S anchor G hS) hm
  change Measure.map e.symm ((volume.restrict e.target).withDensity
    (fun z => ENNReal.ofReal (((1:ℕ):ℝ)⁻¹ *
      I06956.metricDensity (P037IncomingMetric.nativeMetric x d n hn S anchor G hS) (.inr ia) z))) =
    (P037IncomingMeasure.nativeMeasure x d n hn S hS).restrict (e.symm '' e.target)
  simp only [Nat.cast_one,inv_one,one_mul]
  calc
    _ = Measure.map e.symm (lam.restrict e.target) := by
      apply congrArg (Measure.map e.symm)
      rw [restrict_withDensity e.open_target.measurableSet]
      apply withDensity_congr_ae
      filter_upwards [ae_restrict_mem e.open_target.measurableSet] with z hz
      exact congrArg ENNReal.ofReal (P053TailDensity.incoming_density x d n hn S anchor G hS ia z hz)
    _ = (P037IncomingMeasure.nativeMeasure x d n hn S hS).restrict e.source := he
    _ = _ := congrArg ((P037IncomingMeasure.nativeMeasure x d n hn S hS).restrict)
      (show e.symm '' e.target = e.source from e.symm.image_source_eq_target).symm

theorem outgoing_tail_atlas_measure (ia : OutgoingChartIndex x d n hn × ℝ) :
    let A := P037OutgoingAtlas.nativeAtlas x d n hn S anchor G hS
    Measure.map (A.projection (.inr ia))
      (P053.NativeChartMeasure.coordinateMeasure A (.inr ia)
        (fun z => (A.order (.inr ia) : ℝ)⁻¹ *
          I06956.metricDensity (P037OutgoingMetric.nativeMetric x d n hn S anchor G hS) (.inr ia) z)) =
      (actualGG40NativeSeamMeasure x d n hn S anchor G).restrict
        (A.projection (.inr ia) '' A.domain (.inr ia)) := by
  let c := (outgoingCylinderChartE4 x d n hn ia).toOpenPartialHomeomorph
  let f := (P037OutgoingAtlas.tailChart x d n hn S anchor G ia).toOpenPartialHomeomorph
  let j := P053.SignedTailMeasure.real (Y := OutgoingBoundary x d n) (Ioi (-G.gamma))
  have hj : IsOpenEmbedding j := IsOpenEmbedding.id.prodMap
    (gg40SignedTailTime G.gamma).isOpen.isOpenEmbedding_subtypeVal
  have hs : f.source = j ⁻¹' c.source := by
    change (productOpenInclusion (M := OutgoingBoundary x d n) 𝓘(ℝ,BoundaryCoord) (gg40SignedTailTime G.gamma)
      (P037OutgoingAtlas.signedTime_nonempty x d n hn S anchor G)).source ∩ _ = _
    rw [productOpenInclusion_source,univ_inter]
    rfl
  have hv : ∀ q, f q = c (j q) := fun _ => rfl
  let mu := (sameOutgoingBoundaryMeasure x d n S hn anchor G).prod (volume : Measure ℝ)
  let lam := volume.withDensity (fun z => ENNReal.ofReal
    (I06956.metricDensity (P037CylinderMetric.outgoingCylinder x d n hn S anchor G) ia z))
  have hm := P053.PullbackChartMeasure.map_inverse_pullback f c j hj hs hv mu lam
    (outgoing_cylinder_inverse_map x d n hn S anchor G ia)
  let post := actualGG40SignedTailPosting x d n hn S anchor G
  have hp := actualGG40SignedTailPosting_isOpenEmbedding x d n hn S anchor G
  let e := f.lift_openEmbedding hp
  have he := P053.LiftedChartMeasure.map_inverse_lift f post hp
    (Measure.comap j mu) (actualGG40NativeSeamMeasure x d n hn S anchor G) lam
    (outgoing_short_tail_measure x d n hn S anchor G hS) hm
  change Measure.map e.symm ((volume.restrict e.target).withDensity
    (fun z => ENNReal.ofReal (((1:ℕ):ℝ)⁻¹ *
      I06956.metricDensity (P037OutgoingMetric.nativeMetric x d n hn S anchor G hS) (.inr ia) z))) =
    (actualGG40NativeSeamMeasure x d n hn S anchor G).restrict (e.symm '' e.target)
  simp only [Nat.cast_one,inv_one,one_mul]
  calc
    _ = Measure.map e.symm (lam.restrict e.target) := by
      apply congrArg (Measure.map e.symm)
      rw [restrict_withDensity e.open_target.measurableSet]
      apply withDensity_congr_ae
      filter_upwards [ae_restrict_mem e.open_target.measurableSet] with z hz
      exact congrArg ENNReal.ofReal (P053TailDensity.outgoing_density x d n hn S anchor G hS ia z hz)
    _ = (actualGG40NativeSeamMeasure x d n hn S anchor G).restrict e.source := he
    _ = _ := congrArg ((actualGG40NativeSeamMeasure x d n hn S anchor G).restrict)
      (show e.symm '' e.target = e.source from e.symm.image_source_eq_target).symm

#print axioms incoming_cylinder_inverse_map
#print axioms outgoing_cylinder_inverse_map
#print axioms incoming_tail_atlas_measure
#print axioms outgoing_tail_atlas_measure
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053CapChartMeasure
end
