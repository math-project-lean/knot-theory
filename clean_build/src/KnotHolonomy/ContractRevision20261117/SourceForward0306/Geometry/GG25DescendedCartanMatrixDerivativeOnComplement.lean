import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25NativeProjectedCartanHasMatrixDerivative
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
local instance descentCurveGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance descentCurveGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance descentCurveGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance descentCurveGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open GG13StrictEndLocation
variable {p : Completion.Surface d.disk}
open GG21PhysicalCoefficient
open GG21NativeTransportCoefficient GG21PhysicalODEReadback
include hPositive D20 in
theorem physicalBoundaryCartan_native_ODE [NeZero n] (γ : ℝ→KnotHolonomy.Family.KnotComplement.Complement d.representative) (t : ℝ)
    (hγ : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 3) ∞ γ t) :
    boundaryMatrixEvolution (descendedMatrixCurve x d S hS hAb anchor γ) (trueBoundaryMatrixSpeed x d S γ t) t := by
  obtain ⟨L,cL,pr⟩ := actual_spatial_lift_of_boundary_curve x d S γ t hγ.continuousAt
  let β := fun u=>actualBoundaryCoverProjection x d n (L u)
  have hp : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 3) ∞ β t := Eq.mpr (congrArg (fun g=>ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 3) ∞ g t) pr) hγ
  have law := actual_lifted_Cartan_satisfies_matrix_equation x d S hS hAb hPositive anchor D20 L t cL hp
  let F := fun u=>modelMatrix (actualChosenCoverModelFrame x d S hAb (L u) (actualInitialCartanColour x d S hS hAb anchor))
  have eqF : F=descendedMatrixCurve x d S hS hAb anchor γ := by
    funext u
    exact congrArg modelMatrix ((trueBoundaryCartan_on_each_spatial_lift x d S hS hAb hPositive anchor D20 (L u)).symm.trans
      (congrArg (actualCartanBoundaryValue x d S hS hAb anchor) (congrFun pr u)))
  exact Eq.mp (congrArg₂ (fun f g=>boundaryMatrixEvolution f (trueBoundaryMatrixSpeed x d S g t) t) eqF pr) law
#print axioms physicalBoundaryCartan_native_ODE
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
