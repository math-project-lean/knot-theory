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
local instance nativePhysicalMatrixColumnGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance nativePhysicalMatrixColumnGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance nativePhysicalMatrixColumnGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance nativePhysicalMatrixColumnGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open GG13StrictEndLocation
variable {p : Completion.Surface d.disk}
open GG21PhysicalCoefficient
open GG21NativeTransportCoefficient GG21PhysicalODEReadback
open GG21ModelDerivative
open KnotHolonomy.Analysis.SU2AngularConnection
def literalMatrixEval (v : SU2Model) : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] SU2Model :=
  (show Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] SU2Model from {
    toFun := fun B=>WithLp.toLp 2 (fun i=>∑j : Fin 2,B i j*v j)
    map_add' := by intro B C; ext i; simp [Fin.sum_univ_two,add_mul]; ring
    map_smul' := by intro c B; ext i; simp [Fin.sum_univ_two,Complex.real_smul]; ring }).toContinuousLinearMap
theorem literalMatrixEval_commutator (B C : Matrix (Fin 2) (Fin 2) ℂ) (v : SU2Model) :
    literalMatrixEval v (-(B*C-C*B)) + literalMatrixEval (literalMatrixEval v C) B -
      literalMatrixEval (literalMatrixEval v B) C=0 := by
  ext i; change _ + _ - _ = (0:ℂ)
  simp [literalMatrixEval,Matrix.mul_apply,Fin.sum_univ_two]; ring
#print axioms literalMatrixEval_commutator
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
