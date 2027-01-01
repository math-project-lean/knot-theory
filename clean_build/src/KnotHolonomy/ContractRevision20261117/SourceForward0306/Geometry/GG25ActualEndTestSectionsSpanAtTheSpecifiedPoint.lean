import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25TrueSmoothTestSectionInActualEndFrame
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
local instance genuineOriginalPhysicalSpanningTestGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance genuineOriginalPhysicalSpanningTestGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance genuineOriginalPhysicalSpanningTestGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance genuineOriginalPhysicalSpanningTestGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open GG13StrictEndLocation
variable {p : Completion.Surface d.disk}
open GG21PhysicalCoefficient
open GG21NativeTransportCoefficient GG21PhysicalODEReadback
open GG21ModelDerivative
open GG21EndMatrixDictionary GG21EndAlong GG21EndAdjoint
open KnotHolonomy.Analysis.SU2AngularConnection
theorem actual_smooth_sections_realize_every_original_end_frame (side : Bool)
    (q : physicalEndOpen S.completion side) {ι : Type*} (b : Module.Basis ι ℝ AdjointModel) :
    ∃ T : ι → Section S.bundle, (∀ j,SmoothSection S.bundle S.adjoint (T j)) ∧
      (∀ j,originalAdjointEndFrame S.bundle side q.val q.property (T j q.val)=b j) ∧
      (letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
       ∀ j, ContMDiffAt (𝓡 4) 𝓘(ℝ,AdjointModel) ∞ (fun u : physicalEndOpen S.completion side=>
        originalAdjointEndFrame S.bundle side u.val u.property (T j u.val)) q) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  have ex (j : ι) : ∃ T : Section S.bundle, SmoothSection S.bundle S.adjoint T ∧ T q.val=(originalAdjointEndFrame S.bundle side q.val q.property).symm (b j) :=
    KnotHolonomy.ContractRevision20261020.NativeCurvatureUniqueness.smoothSection_value_exists
      (𝓡 4) AdjointModel (Fiber S.bundle) q.val _
  choose T hT val using ex
  exact ⟨T,hT,fun j=>by rw [val,LinearIsometryEquiv.apply_symm_apply],
    fun j=>genuine_test_section_end_frame_smooth x d S side (T j) (hT j) q⟩
#print axioms actual_smooth_sections_realize_every_original_end_frame
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
