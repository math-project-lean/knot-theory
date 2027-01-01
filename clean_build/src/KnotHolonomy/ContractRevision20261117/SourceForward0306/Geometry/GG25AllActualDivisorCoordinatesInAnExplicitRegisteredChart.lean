import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25OriginalTwoStrataEquivalenceHasExactFibreValues
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ActualNormalizedRegistrationAtEveryPointOfTheOldAxis
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG17 GG20 GG22 GG24 GG01 GG13CoverNative
universe u


open GG13 GG14
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (p₁ p₂ : Completion.Surface d.disk)
local notation "N" => normalUniformizingCoordinates n
set_option quotPrecheck false
local notation "C₁" => (S.atlas.charts p₁).chart
local notation "C₂" => (S.atlas.charts p₂).chart
local notation "F₁" => uniformizingMap S.completion n C₁
local notation "F₂" => uniformizingMap S.completion n C₂

open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
local notation "m(" p ")" => actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
open MeasureTheory
open GG26CanonicalFibre KnotHolonomy.FullContracts20261013.ASDNormalConventions
variable (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (hPositive : PositiveNormalConvention S)
  (anchor : Circle) (D20 : GG20Data x d S anchor)
variable {a : axisPlane} {r : ℝ} (f : C(axisBox a r,Model 4)) (post : axisBoxPosting x d S p₁ p₂ f)




open GG21AdjointConjugation
local instance honestMixedChartReadGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance honestMixedChartReadGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance honestMixedChartReadGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance honestMixedChartReadGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open KnotHolonomy.ContractRevision20261109 SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.Dots.Development.ImmersedCobordism
variable [NeZero n]
local notation "TC" => TruePhysicalFrameChart x d S hS hAb anchor
include hPositive D20 in
theorem original_smooth_colour_represents_single_frame_on_divisor (T : TC) (z : ActualOutgoingFilledSeam x d n) (q : axisBox T.a T.A.r)
    (axis : q.2.val=0) (eq : T.X.F (boxIncl T.A.le q)=z) :
    ∃ u : RegisteredAt x d S hS hAb anchor z,∀ v : V S hS hAb anchor,
      HEq (actualFullPhysicalFrame x d S hS hAb hPositive anchor D20 z v)
        (inTrueChart x d S hS hAb anchor z u (fullRealPostingFrame x d S hS hAb anchor T.A q v)) := by
  have knot := (T.X.branch (boxIncl T.A.le q)).mpr axis
  change (T.X.F (boxIncl T.A.le q)).val.1.1∈range d.representative at knot
  rw [eq] at knot
  have br : z.val.2∈range (capBranchInclusion x d n) := (capBranchedProjection_divisor_iff x d n _).mp (by
    rw [z.property]; exact (collarKnot_divisor x d _).mpr knot)
  obtain ⟨U,center,read⟩ := registered_patch_preserves_its_own_frame_at_every_axis_point x d S hS hAb hPositive anchor D20 T q axis
  let u : RegisteredAt x d S hS hAb anchor z := ⟨U,center.trans eq⟩
  refine ⟨u,fun v=>?_⟩
  have h := one_actual_frame_original_chart_readback x d S hS hAb hPositive anchor D20 z br u v
  exact h.trans (heq_of_eq (congrArg (inTrueChart x d S hS hAb anchor z u) (read v)))
#print axioms original_smooth_colour_represents_single_frame_on_divisor
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
