import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ActualOriginalSmoothSectionOfEveryPhysicalCartanGerm
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise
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
local instance actualResultgenuineEndColumnGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance actualResultgenuineEndColumnGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance actualResultgenuineEndColumnGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance actualResultgenuineEndColumnGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open GG13StrictEndLocation
variable {p : Completion.Surface d.disk}
open GG21PhysicalCoefficient
open GG21NativeTransportCoefficient GG21PhysicalODEReadback
open GG21ModelDerivative
open KnotHolonomy.Analysis.SU2AngularConnection
open GG21EndAdjoint GG21EndFrame GG21PhysicalCoefficient
include hPositive D20 in
theorem original_Cartan_has_an_actual_global_realization_with_GG27_zero [NeZero n]
    (a₀ q : physicalEndOpen S.completion true) (ht : 1<actualAttachedTime d.disk q.val.val) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ∃ T : Section S.bundle, SmoothSection S.bundle S.adjoint T ∧
      (∀ᶠ u in 𝓝 q,T u.val=descendedOriginalCartan x d S hS hAb anchor u) ∧
      ∀ X : TangentSpace (𝓡 4) q.val,S.nativeAdjoint.val T q.val X=0 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  obtain ⟨T,sm,germ⟩ := actual_global_smooth_Cartan_germ x d S hS hAb hPositive anchor D20 q
  exact ⟨T,sm,germ,original_GG27_on_every_realization_of_Cartan_germ x d S hS hAb hPositive anchor D20 a₀ q T sm ht germ⟩
#print axioms original_Cartan_has_an_actual_global_realization_with_GG27_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
