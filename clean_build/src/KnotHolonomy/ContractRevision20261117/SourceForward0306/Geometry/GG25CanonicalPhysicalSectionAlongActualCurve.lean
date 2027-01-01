import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25OriginalCartanSpatialFibreReadbackOnly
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
local instance explicitMatrixCostCNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance explicitMatrixCostCNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance explicitMatrixCostCOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance explicitMatrixCostCOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open GG13StrictEndLocation
variable {p : Completion.Surface d.disk}
open GG21PhysicalCoefficient
open GG21NativeTransportCoefficient GG21PhysicalODEReadback
def boundaryMatrixEvolution (F : ℝ→Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) : Prop :=
  HasDerivAt F (-(B * F t - F t * B)) t
def trueBoundaryMatrixSpeed (γ : ℝ→KnotHolonomy.Family.KnotComplement.Complement d.representative) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (S.boundary true).val (γ t) (mfderiv 𝓘(ℝ,ℝ) (𝓡 3) γ t 1)
def descendedMatrixCurve (γ : ℝ→KnotHolonomy.Family.KnotComplement.Complement d.representative) : ℝ→Matrix (Fin 2) (Fin 2) ℂ :=
  fun t=>modelMatrix (actualCartanBoundaryValue x d S hS hAb anchor (γ t))
include S in
theorem genuine_spatial_section_at (y : KnotHolonomy.Family.KnotComplement.Complement d.representative) :
    ∃ L : KnotHolonomy.Family.KnotComplement.Complement d.representative→ActualBoundaryCover x d n,
      ContinuousAt L y ∧ ∀ b,actualBoundaryCoverProjection x d n (L b)=b := by
  let sec := actualPhysicalEndSection S.completion true
  let L := fun b=>actualPhysicalLocalLift x d S.completion n (sec y) (sec b)
  have cl : ContinuousAt L y := (actualPhysicalLocalLift_continuousAt x d S.completion n _).comp sec.continuous.continuousAt
  have pr (b) : actualBoundaryCoverProjection x d n (L b)=b := (actualPhysicalLocalLift_projection x d S.completion n _ _).trans (actualPhysicalEndProjection_section S.completion true _)
  exact ⟨L,cl,pr⟩
include S in
theorem actual_spatial_lift_of_boundary_curve (γ : ℝ→KnotHolonomy.Family.KnotComplement.Complement d.representative) (t : ℝ) (hγ : ContinuousAt γ t) :
    ∃ L : ℝ→ActualBoundaryCover x d n, ContinuousAt L t ∧ (fun u=>actualBoundaryCoverProjection x d n (L u))=γ := by
  obtain ⟨l,c,pr⟩ := genuine_spatial_section_at x d S (γ t)
  exact ⟨l ∘ γ,c.comp hγ,funext (fun u=>pr (γ u))⟩
#print axioms actual_spatial_lift_of_boundary_curve
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
