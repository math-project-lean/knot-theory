import P046CompositionBoundaryFrame

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open Set Function MeasureTheory
open scoped ContDiff Topology BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P046RD02
open Geometry Geometry.GG26CanonicalFibre Geometry.GG26 Geometry.GG17
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open Geometry.GG21AdjointConjugation Geometry.GG21PhysicalCoefficient
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261125.P003
open P038Geometry P037OriginalFlat P046.ExteriorSymbol
open P046.BoundaryExteriorCoordinates
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (side : Bool)
local notation "A" => BoundaryActualAtlas.atlas S hS side
local notation "g" => BoundaryActualMetric.metric S hS side
local notation "F0" => InitialFibre x d S hS hAb anchor

theorem physicalCoordinates_inner (i : (A).Chart) (z : (A).Model)
    (form other : ActualGraded x d S hS hAb anchor side) :
    inner ℝ (physicalCoordinates x d S hS hAb anchor side i z form)
      (physicalCoordinates x d S hS hAb anchor side i z other) =
      gradedMetricPairing (actualTangentBasis g i z) form other := by
  rw [physicalCoordinates_apply, physicalCoordinates_apply, flattenEuclidean_inner]
  simp only [LinearIsometryEquiv.inner_map_map, gradedMetricPairing]

/-- Literal actual boundary volume density times the full physical exterior
metric, applied to sections in their fixed original coordinates. -/
def originalBoundaryPairing (i : (A).Chart) (z : (A).Model)
    (a b : EuclideanSpace ℝ (Fin 24)) : ℝ :=
  P038.BoundaryPhysicalFrames.density S hS side i z *
    gradedMetricPairing (actualTangentBasis g i z)
      ((fixedCoordinates x d S hS hAb anchor side).symm a)
      ((fixedCoordinates x d S hS hAb anchor side).symm b)

/-- U is exactly the isometry from the actual original boundary metric and
volume pairing to the Lebesgue coefficient pairing. -/
theorem fullNormalization_inner (i : (A).Chart) (z : (A).Model)
    (hz : z ∈ (A).domain i) (a b : EuclideanSpace ℝ (Fin 24)) :
    inner ℝ (fullNormalization x d S hS hAb anchor side i z a)
      (fullNormalization x d S hS hAb anchor side i z b) =
      originalBoundaryPairing x d S hS hAb anchor side i z a b := by
  let h : ℝ := P038.BoundaryPhysicalFrames.halfDensity S hS side i z
  have hh : h * h = P038.BoundaryPhysicalFrames.density S hS side i z := by
    change Real.sqrt _ * Real.sqrt _ = _
    exact Real.mul_self_sqrt (P038.BoundaryPhysicalFrames.density_positive S hS side i z hz).le
  change inner ℝ
    (h • physicalCoordinates x d S hS hAb anchor side i z
      ((fixedCoordinates x d S hS hAb anchor side).symm a))
    (h • physicalCoordinates x d S hS hAb anchor side i z
      ((fixedCoordinates x d S hS hAb anchor side).symm b)) = _
  rw [real_inner_smul_left, real_inner_smul_right, physicalCoordinates_inner, ← mul_assoc, hh]
  rfl

theorem originalBoundaryPairing_inverse (i : (A).Chart) (z : (A).Model)
    (hz : z ∈ (A).domain i) (a b : EuclideanSpace ℝ (Fin 24)) :
    originalBoundaryPairing x d S hS hAb anchor side i z
      (fullNormalizationInverse x d S hS hAb anchor side i z a)
      (fullNormalizationInverse x d S hS hAb anchor side i z b) = inner ℝ a b := by
  rw [← fullNormalization_inner x d S hS hAb anchor side i z hz,
    fullNormalization_inverse x d S hS hAb anchor side i z hz,
    fullNormalization_inverse x d S hS hAb anchor side i z hz]

theorem integral_originalBoundaryPairing (i : (A).Chart)
    (u v : (A).Model → EuclideanSpace ℝ (Fin 24)) :
    (∫ z in (A).domain i, originalBoundaryPairing x d S hS hAb anchor side i z (u z) (v z)) =
      ∫ z in (A).domain i, inner ℝ
        (fullNormalization x d S hS hAb anchor side i z (u z))
        (fullNormalization x d S hS hAb anchor side i z (v z)) := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem ((A).domain_open i).measurableSet] with z hz
  exact (fullNormalization_inner x d S hS hAb anchor side i z hz (u z) (v z)).symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P046RD02
