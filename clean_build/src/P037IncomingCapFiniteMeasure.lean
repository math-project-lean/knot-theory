import P015SameIncomingCollarMeasure

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1800000
open Set Function Topology MeasureTheory Metric
open scoped Topology ENNReal

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037IncomingMeasure
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingPhysicalMeasure001
open Geometry.GG41 Geometry.GG41Original Geometry.GG41IncomingMeasure
open Geometry.GG41IncomingCollarGlobal Geometry.GG41IncomingPhysicalMeasure
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩
local instance : MeasurableSpace UnitS3 := borel _
local instance : BorelSpace UnitS3 := ⟨rfl⟩

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions)

include B hS in
/-- The unchanged original open native cap has finite volume: its deep closed
ball is compact, and its remaining collar is the actual accepted finite product.
This does not assert finite volume of the noncompact auxiliary cap. -/
theorem originalCapVolume_finite : IsFiniteMeasure (incomingActualMetricVolume x d S hn) := by
  let σ := incomingActualMetricVolume x d S hn
  letI := incomingActualMetricVolume_finiteOnCompacts x d S hS hn
  letI := incomingBoundaryMeasure_finite x d S hS hn
  letI := incomingRawTimeMeasure_finite x d B.gamma
  have hrestricted : IsFiniteMeasure (σ.restrict (incomingNativeCollarSet x d B.gamma)) := by
    change IsFiniteMeasure ((incomingActualMetricVolume x d S hn).restrict _)
    rw [incomingNativeCollarSet_eq,
      ←incomingActualMetricVolume_product_pushforward x d S hS hn B.gamma B.gamma_le_incoming]
    infer_instance
  letI := hrestricted
  have hcollar : σ (incomingNativeCollarSet x d B.gamma) < ∞ := by
    simpa using (measure_lt_top (σ.restrict (incomingNativeCollarSet x d B.gamma)) univ)
  let w := capAttachmentWidth x d
  have hw : 0<w := capAttachmentWidth_pos x d
  let r : ℝ := 1-B.gamma/(2*w)
  have hr1 : r<1 := by
    dsimp [r]
    exact sub_lt_self _ (div_pos B.gamma_pos (mul_pos (by norm_num) hw))
  have hrhalf : (1/2:ℝ)<r := by
    have h : B.gamma/(2*w)<(1/2:ℝ) := (div_lt_iff₀ (by positivity : 0<2*w)).mpr (by
      have hb := B.gamma_lt_width
      change B.gamma < w at hb
      nlinarith)
    dsimp [r];linarith
  have hclock : (2*w)*(1-r)=B.gamma := by
    dsimp [r]
    field_simp [ne_of_gt hw]
    <;> ring
  let K : Set incomingCapBall := {z | ‖z.val‖≤r}
  have hK : IsCompact K := by
    have hs : closedBall (0:E4) r ⊆ range (Subtype.val : incomingCapBall → E4) := by
      rintro z hz
      refine ⟨⟨z,?_⟩,rfl⟩
      change z ∈ ball (0:E4) 1
      exact mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hr1)
    have he : IsInducing (Subtype.val : incomingCapBall → E4) := IsInducing.subtypeVal
    have hc : IsCompact ((Subtype.val : incomingCapBall → E4) ⁻¹' closedBall (0:E4) r) :=
      (he.isCompact_preimage_iff hs).mpr (isCompact_closedBall (0:E4) r)
    simpa only [K,preimage_setOf_eq,closedBall,dist_zero_right] using hc
  have hcover : univ ⊆ K ∪ incomingNativeCollarSet x d B.gamma := by
    intro z _
    by_cases hz : ‖z.val‖≤r
    · exact Or.inl hz
    · right
      rw [incomingNativeCollarSet_iff]
      refine ⟨hrhalf.trans (lt_of_not_ge hz),mem_ball_zero_iff.mp z.property,?_⟩
      change 2*w*(1-‖z.val‖)<B.gamma
      nlinarith [lt_of_not_ge hz]
  refine ⟨?_⟩
  exact (measure_mono hcover).trans_lt
    ((measure_union_le K (incomingNativeCollarSet x d B.gamma)).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top,hcollar⟩))

#print axioms originalCapVolume_finite
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037IncomingMeasure
