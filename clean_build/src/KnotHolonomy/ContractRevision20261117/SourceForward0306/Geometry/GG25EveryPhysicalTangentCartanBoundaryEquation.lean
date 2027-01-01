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
local instance allCartesianBoundarySlotGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance allCartesianBoundarySlotGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance allCartesianBoundarySlotGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance allCartesianBoundarySlotGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open GG13StrictEndLocation
variable {p : Completion.Surface d.disk}
open GG21PhysicalCoefficient
open GG21NativeTransportCoefficient GG21PhysicalODEReadback
open GG21ModelDerivative
include hPositive D20 in
theorem true_Cartan_matrix_boundary_every_tangent [NeZero n] (y : KnotHolonomy.Family.KnotComplement.Complement d.representative)
    (w : TangentSpace (𝓡 3) y) :
    let C := fun b=>modelMatrix (actualCartanBoundaryValue x d S hS hAb anchor b)
    let B := (S.boundary true).val y w
    mvfderiv (𝓡 3) C y w= -(B * C y - C y * B) := by
  let C := fun b=>modelMatrix (actualCartanBoundaryValue x d S hS hAb anchor b)
  have smC : ContMDiff (𝓡 3) 𝓘(ℝ,Matrix (Fin 2) (Fin 2) ℂ) ∞ C :=
    modelMatrixCLM.contDiff.contMDiff.comp (original_boundary_Cartan_smooth x d S hS hAb hPositive anchor D20)
  obtain ⟨γ,hy,sg,hv⟩ := any_physical_boundary_tangent_has_test_curve x d y w
  let V := mfderiv 𝓘(ℝ,ℝ) (𝓡 3) γ 0 1
  have law := physicalBoundaryCartan_native_ODE x d S hS hAb hPositive anchor D20 γ 0 sg
  change HasDerivAt (C ∘ γ) (-((S.boundary true).val (γ 0) V*C (γ 0)-C (γ 0)*(S.boundary true).val (γ 0) V)) 0 at law
  have co := mvfderiv_comp_apply (0:ℝ) ((smC (γ 0)).mdifferentiableAt (by simp)) (sg.mdifferentiableAt (by simp)) (1:ℝ)
  rw [mvfderiv_eq_fderiv,law.hasFDerivAt.fderiv] at co
  have ee : mvfderiv (𝓡 3) C (γ 0) V= -((S.boundary true).val (γ 0) V*C (γ 0)-C (γ 0)*(S.boundary true).val (γ 0) V) := by
    have pr := co.symm
    change mvfderiv (𝓡 3) C (γ 0) V=(1:ℝ) • (-((S.boundary true).val (γ 0) V*C (γ 0)-C (γ 0)*(S.boundary true).val (γ 0) V)) at pr
    simpa only [one_smul] using pr
  rw [show (V:Model 3)=w from hv,hy] at ee
  exact ee
#print axioms true_Cartan_matrix_boundary_every_tangent
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
