import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25TangentVelocityInActualPhysicalBoundary
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25DescendedCartanMatrixDerivativeOnComplement
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25CartanOnOriginalSmoothBoundary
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
local instance originalEndMatrixTestGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance originalEndMatrixTestGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance originalEndMatrixTestGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance originalEndMatrixTestGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open GG13StrictEndLocation
variable {p : Completion.Surface d.disk}
open GG21PhysicalCoefficient
open GG21NativeTransportCoefficient GG21PhysicalODEReadback
open GG21ModelDerivative
open GG21EndMatrixDictionary GG21EndAlong GG21EndAdjoint
open KnotHolonomy.Analysis.SU2AngularConnection
theorem genuine_test_section_end_matrix_smooth (side : Bool) (T : Section S.bundle)
    (hT : SmoothSection S.bundle S.adjoint T) (q : ASDGeometry.Complement S.completion)
    (hq : q.val∈actualEndOpen S.completion side) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ContMDiffAt (𝓡 4) 𝓘(ℝ,Matrix (Fin 2) (Fin 2) ℂ) ∞ (fun y=>endMatrix S side y (T y)) q := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  apply contMDiffAt_pi_space.mpr; intro i
  apply contMDiffAt_pi_space.mpr; intro j
  exact ((EuclideanSpace.proj (𝕜:=ℂ) i).restrictScalars ℝ).contDiff.contMDiff.contMDiffAt.comp q
    (originalEndColumn_smoothAt S side T hT (EuclideanSpace.basisFun (Fin 2) ℂ j) q hq)
theorem genuine_test_section_end_frame_smooth (side : Bool) (T : Section S.bundle)
    (hT : SmoothSection S.bundle S.adjoint T) (q : physicalEndOpen S.completion side) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ContMDiffAt (𝓡 4) 𝓘(ℝ,AdjointModel) ∞ (fun y : physicalEndOpen S.completion side=>
      originalAdjointEndFrame S.bundle side y.val y.property (T y.val)) q := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective modelMatrixCLM.toLinearMap
    (LinearMap.ker_eq_bot.mpr modelMatrixCLM_injective)
  have h := g.toContinuousLinearMap.contDiff.contMDiff.contMDiffAt.comp q
    ((genuine_test_section_end_matrix_smooth x d S side T hT q.val q.property).comp q contMDiff_subtype_val.contMDiffAt)
  apply h.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall; intro y
  change _=g.toContinuousLinearMap (endMatrix S side y.val (T y.val))
  rw [endMatrix_originalFrame S side y.val y.property (T y.val)]
  exact (congrArg (fun L : AdjointModel →ₗ[ℝ] AdjointModel => L (originalAdjointEndFrame S.bundle side y.val y.property (T y.val))) hg).symm
#print axioms genuine_test_section_end_matrix_smooth
#print axioms genuine_test_section_end_frame_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
