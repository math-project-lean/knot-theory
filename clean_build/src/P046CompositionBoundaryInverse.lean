import P046CompositionBoundaryFourier

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
open Set Function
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
open P046.BoundaryExteriorCoordinates P046.SymbolFourier I07FourierCore
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (side : Bool)
local notation "A" => BoundaryActualAtlas.atlas S hS side
local notation "g" => BoundaryActualMetric.metric S hS side
local notation "F0" => InitialFibre x d S hS hAb anchor

def boundaryRealInverse (i : (A).Chart) (z ξ : (A).Model) :
    EuclideanSpace ℝ (Fin 24) →L[ℝ] EuclideanSpace ℝ (Fin 24) :=
  -(covectorSquare x d S hS side i z (boundaryFrequencyCovector x d S hS side ξ))⁻¹ •
    boundaryRealSymbol x d S hS side i z ξ

theorem boundaryRealInverse_left (i : (A).Chart) (z ξ : (A).Model) (hξ : ξ ≠ 0)
    (a : EuclideanSpace ℝ (Fin 24)) :
    boundaryRealInverse x d S hS side i z ξ (boundaryRealSymbol x d S hS side i z ξ a) = a := by
  have hn := ne_of_gt (actual_covectorSquare_positive x d S hS side i z
    (boundaryFrequencyCovector x d S hS side ξ) (boundaryFrequencyCovector_ne_zero x d S hS side ξ hξ))
  change -(covectorSquare x d S hS side i z (boundaryFrequencyCovector x d S hS side ξ))⁻¹ •
    boundaryRealSymbol x d S hS side i z ξ (boundaryRealSymbol x d S hS side i z ξ a) = a
  rw [boundaryRealSymbol_square, smul_smul, neg_mul_neg, inv_mul_cancel₀ hn, one_smul]

theorem boundaryRealInverse_right (i : (A).Chart) (z ξ : (A).Model) (hξ : ξ ≠ 0)
    (a : EuclideanSpace ℝ (Fin 24)) :
    boundaryRealSymbol x d S hS side i z ξ (boundaryRealInverse x d S hS side i z ξ a) = a := by
  have hn := ne_of_gt (actual_covectorSquare_positive x d S hS side i z
    (boundaryFrequencyCovector x d S hS side ξ) (boundaryFrequencyCovector_ne_zero x d S hS side ξ hξ))
  change boundaryRealSymbol x d S hS side i z ξ
    (-(covectorSquare x d S hS side i z (boundaryFrequencyCovector x d S hS side ξ))⁻¹ •
      boundaryRealSymbol x d S hS side i z ξ a) = a
  rw [map_smul, boundaryRealSymbol_square, smul_smul, neg_mul_neg, inv_mul_cancel₀ hn, one_smul]

theorem boundaryRealInverse_physical (i : (A).Chart) (z ξ : (A).Model)
    (form : ActualGraded x d S hS hAb anchor side) :
    boundaryRealInverse x d S hS side i z ξ
      (physicalCoordinates x d S hS hAb anchor side i z form) =
      physicalCoordinates x d S hS hAb anchor side i z
        (actualInverse x d S hS hAb anchor side i z
          (boundaryFrequencyCovector x d S hS side ξ) form) := by
  change _ = physicalCoordinates x d S hS hAb anchor side i z
    (-(covectorSquare x d S hS side i z (boundaryFrequencyCovector x d S hS side ξ))⁻¹ •
      actualSymbol x d S hS hAb anchor side i z (boundaryFrequencyCovector x d S hS side ξ) form)
  rw [map_smul, ← boundaryRealSymbol_physical]
  rfl

def boundaryFourierInverse (i : (A).Chart) (z ξ : (A).Model) : Mat 24 :=
  fourierFactor⁻¹ • complexifyMatrix (clmMatrix (boundaryRealInverse x d S hS side i z ξ))

theorem boundary_real_symbol_inverse_right (i : (A).Chart) (z ξ : (A).Model) (hξ : ξ ≠ 0) :
    clmMatrix (boundaryRealSymbol x d S hS side i z ξ) *
      clmMatrix (boundaryRealInverse x d S hS side i z ξ) = 1 := by
  rw [← clmMatrix_comp]
  have h : (boundaryRealSymbol x d S hS side i z ξ).comp
      (boundaryRealInverse x d S hS side i z ξ) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 24)) := by
    ext a : 1
    exact boundaryRealInverse_right x d S hS side i z ξ hξ a
  rw [h, clmMatrix_id]

theorem boundary_real_symbol_inverse_left (i : (A).Chart) (z ξ : (A).Model) (hξ : ξ ≠ 0) :
    clmMatrix (boundaryRealInverse x d S hS side i z ξ) *
      clmMatrix (boundaryRealSymbol x d S hS side i z ξ) = 1 := by
  rw [← clmMatrix_comp]
  have h : (boundaryRealInverse x d S hS side i z ξ).comp
      (boundaryRealSymbol x d S hS side i z ξ) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 24)) := by
    ext a : 1
    exact boundaryRealInverse_left x d S hS side i z ξ hξ a
  rw [h, clmMatrix_id]

theorem boundary_p1dag_inverse_right (i : (A).Chart) (z ξ : (A).Model) (hξ : ξ ≠ 0) :
    p1dag (boundaryComplexLeading x d S hS side i) z ξ *
      boundaryFourierInverse x d S hS side i z ξ = 1 := by
  rw [boundary_p1dag_readback, boundaryFourierInverse,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_inv_cancel₀ fourierFactor_ne_zero, one_smul, ← complexify_mul,
    boundary_real_symbol_inverse_right x d S hS side i z ξ hξ, complexify_one]

theorem boundary_p1dag_inverse_left (i : (A).Chart) (z ξ : (A).Model) (hξ : ξ ≠ 0) :
    boundaryFourierInverse x d S hS side i z ξ *
      p1dag (boundaryComplexLeading x d S hS side i) z ξ = 1 := by
  rw [boundary_p1dag_readback, boundaryFourierInverse,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_mul_cancel₀ fourierFactor_ne_zero, one_smul, ← complexify_mul,
    boundary_real_symbol_inverse_left x d S hS side i z ξ hξ, complexify_one]

/-- Matrix invertibility is proved from the actual full-graded physical
Clifford inverse, with the original positive Fourier phase. -/
theorem boundary_p1dag_isUnit (i : (A).Chart) (z ξ : (A).Model) (hξ : ξ ≠ 0) :
    IsUnit (p1dag (boundaryComplexLeading x d S hS side i) z ξ) := by
  exact ⟨⟨_,boundaryFourierInverse x d S hS side i z ξ,
    boundary_p1dag_inverse_right x d S hS side i z ξ hξ,
    boundary_p1dag_inverse_left x d S hS side i z ξ hξ⟩,rfl⟩

theorem boundary_inversePrincipal_exact (i : (A).Chart) (z ξ : (A).Model) (hξ : ξ ≠ 0) :
    inversePrincipal (boundaryComplexLeading x d S hS side i) z ξ =
      boundaryFourierInverse x d S hS side i z ξ := by
  rw [inversePrincipal_at_nonzero _ z ξ hξ]
  exact Matrix.inv_eq_right_inv (boundary_p1dag_inverse_right x d S hS side i z ξ hξ)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P046RD02
