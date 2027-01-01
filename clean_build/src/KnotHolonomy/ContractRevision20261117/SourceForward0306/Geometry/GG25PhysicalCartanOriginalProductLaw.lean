import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25DescendedPhysicalCartan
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
local instance boundaryCartanGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance boundaryCartanGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance boundaryCartanGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance boundaryCartanGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open GG13StrictEndLocation
variable {p : Completion.Surface d.disk}
open GG21PhysicalCoefficient
def actualCartanEndValue (q : physicalEndOpen S.completion true) :=
  originalAdjointEndFrame S.bundle true q.val q.property (descendedOriginalCartan x d S hS hAb anchor q)
def actualCartanBoundaryValue (b : KnotHolonomy.Family.KnotComplement.Complement d.representative) :=
  actualCartanEndValue x d S hS hAb anchor (actualPhysicalEndSection S.completion true b)
include hPositive D20 in
theorem actual_cartan_product_readback [NeZero n] (q : physicalEndOpen S.completion true) :
    actualCartanEndValue x d S hS hAb anchor q =
      actualCartanBoundaryValue x d S hS hAb anchor (actualPhysicalEndProjection S.completion true q) := by
  let e := actualRepresentative x d S q
  let q₀ := actualPhysicalEndSection S.completion true (actualPhysicalEndProjection S.completion true q)
  let e₀ : ActualPulledEndCover x d S := ⟨(e.val.1,q₀),e.property.trans (actualPhysicalEndProjection_section S.completion true _).symm⟩
  have h := descendedCartan_on_every_sheet x d S hS hAb hPositive anchor D20 e₀
  change originalAdjointEndFrame S.bundle true q.val q.property (actualCanonicalPhysicalFrame x d S hS hAb anchor e (Cartan S hS hAb anchor)) =
    originalAdjointEndFrame S.bundle true q₀.val q₀.property (descendedOriginalCartan x d S hS hAb anchor e₀.val.2)
  rw [h]
  let v := actualChosenCoverModelFrame x d S hAb e.val.1 (actualBoundaryPathAction x d S hAb (actualInitialBoundaryPath x d S hS hAb anchor)
    (actualInitialEndFrame x d S hS hAb anchor (Cartan S hS hAb anchor)))
  let E := originalAdjointEndFrame S.bundle true q.val q.property
  let E₀ := originalAdjointEndFrame S.bundle true q₀.val q₀.property
  change E (E.symm v)=E₀ (E₀.symm v)
  rw [E.apply_symm_apply,E₀.apply_symm_apply]
include hPositive D20 in
theorem actual_cartan_product_germ [NeZero n] (q : physicalEndOpen S.completion true) :
    actualCartanEndValue x d S hS hAb anchor =ᶠ[𝓝 q]
      actualCartanBoundaryValue x d S hS hAb anchor ∘ actualPhysicalEndProjection S.completion true :=
  Filter.Eventually.of_forall (actual_cartan_product_readback x d S hS hAb hPositive anchor D20)
#print axioms actual_cartan_product_germ
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
