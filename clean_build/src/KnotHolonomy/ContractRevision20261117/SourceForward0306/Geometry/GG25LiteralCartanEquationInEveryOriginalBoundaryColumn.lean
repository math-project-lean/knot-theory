import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25OriginalMatrixColumnsAndBracketAction
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25EveryPhysicalTangentCartanBoundaryEquation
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
local instance physicalColumnsAllBdyGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance physicalColumnsAllBdyGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance physicalColumnsAllBdyGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance physicalColumnsAllBdyGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open GG13StrictEndLocation
variable {p : Completion.Surface d.disk}
open GG21PhysicalCoefficient
open GG21NativeTransportCoefficient GG21PhysicalODEReadback
open GG21ModelDerivative
open KnotHolonomy.Analysis.SU2AngularConnection
def actualPhysicalCartanColumn (v : SU2Model) (b : KnotHolonomy.Family.KnotComplement.Complement d.representative) :=
  literalMatrixEval v (modelMatrix (actualCartanBoundaryValue x d S hS hAb anchor b))
include hPositive D20 in
theorem actualPhysicalCartanColumn_smooth [NeZero n] (v : SU2Model) :
    ContMDiff (𝓡 3) 𝓘(ℝ,SU2Model) ∞ (actualPhysicalCartanColumn x d S hS hAb anchor v) :=
  (literalMatrixEval v).contDiff.contMDiff.comp (modelMatrixCLM.contDiff.contMDiff.comp (original_boundary_Cartan_smooth x d S hS hAb hPositive anchor D20))
include hPositive D20 in
theorem physicalCartan_column_all_tangent_slots [NeZero n] (y : KnotHolonomy.Family.KnotComplement.Complement d.representative)
    (w : TangentSpace (𝓡 3) y) (v : SU2Model) :
    let b := actualPhysicalCartanColumn x d S hS hAb anchor
    let B := (S.boundary true).val y w
    mvfderiv (𝓡 3) (b v) y w +
      WithLp.toLp 2 (fun i=>∑j:Fin 2,B i j*b v y j) -
        b (WithLp.toLp 2 (fun i=>∑j:Fin 2,B i j*v j)) y=0 := by
  let C := fun z=>modelMatrix (actualCartanBoundaryValue x d S hS hAb anchor z)
  let B := (S.boundary true).val y w
  have smC : ContMDiff (𝓡 3) 𝓘(ℝ,Matrix (Fin 2) (Fin 2) ℂ) ∞ C :=
    modelMatrixCLM.contDiff.contMDiff.comp (original_boundary_Cartan_smooth x d S hS hAb hPositive anchor D20)
  have se : ContMDiff 𝓘(ℝ,Matrix (Fin 2) (Fin 2) ℂ) 𝓘(ℝ,SU2Model) ∞ (literalMatrixEval v) := (literalMatrixEval v).contDiff.contMDiff
  have co := mvfderiv_comp_apply y ((se (C y)).mdifferentiableAt (by simp)) ((smC y).mdifferentiableAt (by simp)) w
  rw [mvfderiv_eq_fderiv,(literalMatrixEval v).fderiv] at co
  have vel := true_Cartan_matrix_boundary_every_tangent x d S hS hAb hPositive anchor D20 y w
  change mvfderiv (𝓡 3) C y w= -(B*C y-C y*B) at vel
  change mvfderiv (𝓡 3) ((literalMatrixEval v) ∘ C) y w + literalMatrixEval (literalMatrixEval v (C y)) B - literalMatrixEval (literalMatrixEval v B) (C y)=0
  rw [co]; change literalMatrixEval v (mvfderiv (𝓡 3) C y w) + _ - _=0
  rw [vel]; exact literalMatrixEval_commutator B (C y) v
#print axioms physicalCartan_column_all_tangent_slots
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
