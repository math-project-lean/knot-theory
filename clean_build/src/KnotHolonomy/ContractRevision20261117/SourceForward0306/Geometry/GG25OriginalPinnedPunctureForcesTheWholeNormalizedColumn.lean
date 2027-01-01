import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25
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
local instance originalPinnedDenseUniquenessGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance originalPinnedDenseUniquenessGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance originalPinnedDenseUniquenessGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance originalPinnedDenseUniquenessGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open KnotHolonomy.ContractRevision20261109 SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.Dots.Development.ImmersedCobordism
variable [NeZero n]
local notation "TC" => TruePhysicalFrameChart x d S hS hAb anchor
theorem original_unique_real_normalized_full_column (T : TC) (v : V S hS hAb anchor)
    (g : Model 4 → AdjointModel) :
    let W := fixedNativeBox T.a.val (actualFlatMetricRadius S hS hAb T.p T.a.val T.strict)
    let F := fun y=>actualLocalColourField S hS T.p T.a.val y (T.A.seedIso v)
    ContinuousOn g W → EqOn g F (W ∩ {y | normalProjection y≠0}) → EqOn g F W := by
  let W := fixedNativeBox T.a.val (actualFlatMetricRadius S hS hAb T.p T.a.val T.strict)
  let F := fun y=>actualLocalColourField S hS T.p T.a.val y (T.A.seedIso v)
  change ContinuousOn g W → EqOn g F (W ∩ {y | normalProjection y≠0}) → EqOn g F W
  intro cg agree
  have cf : ContinuousOn F W := (fullRealPostingFrame_smooth x d S hS hAb anchor T.A v).continuousOn
  have e : EqOn g F ((W ∩ W) ∩ {y | normalProjection y≠0}) := fun _ h=>agree ⟨h.1.1,h.2⟩
  have ext := GG25Axis.fullNativeExtensions_unique g F T.a.val T.a.val _ _
    (cg.mono inter_subset_left) (cf.mono inter_subset_left) e
  exact fun y hy=>ext ⟨hy,hy⟩
#print axioms original_unique_real_normalized_full_column
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
