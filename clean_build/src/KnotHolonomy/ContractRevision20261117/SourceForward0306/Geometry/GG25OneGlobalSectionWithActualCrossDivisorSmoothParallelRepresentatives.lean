import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25AllActualDivisorCoordinatesInAnExplicitRegisteredChart
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25AllActualRegularCoordinatesInAnExplicitRegisteredChart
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
local instance certifiedSmoothReadbackGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance certifiedSmoothReadbackGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance certifiedSmoothReadbackGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance certifiedSmoothReadbackGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open KnotHolonomy.ContractRevision20261109 SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.Dots.Development.ImmersedCobordism
variable [NeZero n]
local notation "TC" => TruePhysicalFrameChart x d S hS hAb anchor
include hPositive D20 in
theorem one_global_section_has_actual_smooth_parallel_representatives (T : TC) (v : V S hS hAb anchor) :
    ∃ F : Model 4 → AdjointModel,
      ContDiffOn ℝ ∞ F (fixedNativeBox T.a.val (actualFlatMetricRadius S hS hAb T.p T.a.val T.strict)) ∧
      (∀ (q : axisBox T.a T.A.r) (w : Model 4), fderiv ℝ F (boxPost q) w+
        actualReferenceCoverCoefficients S hS T.p (boxPost q) w (F (boxPost q))=0) ∧
      (∀ (q : axisBox T.a T.A.r) (z : ActualOutgoingFilledSeam x d n), q.2.val=0 → T.X.F (boxIncl T.A.le q)=z →
        ∃ u : RegisteredAt x d S hS hAb anchor z,HEq (actualFullPhysicalFrame x d S hS hAb hPositive anchor D20 z v)
          (inTrueChart x d S hS hAb anchor z u (F (boxPost q)))) ∧
      (∀ (q : punctBox (a:=T.a) (R:=T.A.r)) (z : ActualOutgoingFilledSeam x d n),
        T.X.F (boxIncl T.A.le (incDiskBox q))=z →
        HEq (actualFullPhysicalFrame x d S hS hAb hPositive anchor D20 z v)
          (((S.atlas.charts T.p).fiberIsometry ⟨origPunctPos q,T.X.off_axis (punctResize (T.A.le.trans T.X.le) q)⟩).symm (F (origPunctPos q)))) := by
  let F := fun y=>actualLocalColourField S hS T.p T.a.val y (T.A.seedIso v)
  refine ⟨F,fullRealPostingFrame_smooth x d S hS hAb anchor T.A v,fun q w=>fullRealPostingFrame_parallel x d S hS hAb anchor T.A q w v,?_,?_⟩
  · intro q z axis same
    obtain ⟨u,read⟩ := original_smooth_colour_represents_single_frame_on_divisor x d S hS hAb hPositive anchor D20 T z q axis same
    exact ⟨u,read v⟩
  · intro q z same
    exact original_smooth_colour_represents_single_frame_off_divisor x d S hS hAb hPositive anchor D20 T z q v same
#print axioms one_global_section_has_actual_smooth_parallel_representatives
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
