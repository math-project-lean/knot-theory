import P046CompositionBoundaryEuclidean
import BoundaryFibreCoordinates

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

/-- Original initial-frame coordinates followed by the original fixed
Cartan, real LOWER and imaginary LOWER colour probes. -/
def originalColourLinear : F0 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ((initialFrame S hS hAb anchor).symm.toLinearEquiv.trans nativeHilbertEquiv).trans
    P038.BoundaryCoordinates.colour.toLinearEquiv

def originalColour : F0 ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  { originalColourLinear x d S hS hAb anchor with
    norm_map' := by
      intro v
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      change inner ℝ (P038.BoundaryCoordinates.colour
        (nativeHilbertEquiv ((initialFrame S hS hAb anchor).symm v)))
        (P038.BoundaryCoordinates.colour
          (nativeHilbertEquiv ((initialFrame S hS hAb anchor).symm v))) = inner ℝ v v
      rw [LinearIsometryEquiv.inner_map_map, nativeHilbertEquiv_inner,
        LinearIsometryEquiv.inner_map_map] }

/-- All eight exterior slots of the actual InitialFibre, giving literal
real rank 24 without adding or dropping any form degree. -/
def physicalCoordinates (i : (A).Chart) (z : (A).Model) :
    ActualGraded x d S hS hAb anchor side ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 24) :=
  ((exteriorEquiv (actualTangentBasis g i z)).trans
    (LinearEquiv.piCongrRight (fun _ : Fin 8 =>
      (originalColour x d S hS hAb anchor).toLinearEquiv))).trans
    (flattenEuclidean 8 3).toLinearEquiv

theorem physicalCoordinates_apply (i : (A).Chart) (z : (A).Model)
    (form : ActualGraded x d S hS hAb anchor side) :
    physicalCoordinates x d S hS hAb anchor side i z form =
      flattenEuclidean 8 3 (fun j => originalColour x d S hS hAb anchor
        (readout (actualTangentBasis g i z) form j)) := rfl

/-- Exact metric energy in the true 0,1,2,3 exterior slots. -/
theorem physicalCoordinates_norm_sq (i : (A).Chart) (z : (A).Model)
    (form : ActualGraded x d S hS hAb anchor side) :
    ‖physicalCoordinates x d S hS hAb anchor side i z form‖ ^ 2 =
      ∑ j : Fin 8, ‖readout (actualTangentBasis g i z) form j‖ ^ 2 := by
  rw [physicalCoordinates_apply, flattenEuclidean_norm_sq]
  simp only [LinearIsometryEquiv.norm_map]

/-- Exact readback of the actual full graded wedge-minus-metric-contraction
in the 24 original physical coefficient coordinates. -/
theorem physicalCoordinates_symbol (i : (A).Chart) (z : (A).Model)
    (ξ : (A).Model →L[ℝ] ℝ) (form : ActualGraded x d S hS hAb anchor side) :
    physicalCoordinates x d S hS hAb anchor side i z
      (actualSymbol x d S hS hAb anchor side i z ξ form) =
      cliffordEuclidean (fun j => ξ (actualTangentBasis g i z j))
        (physicalCoordinates x d S hS hAb anchor side i z form) := by
  rw [physicalCoordinates_apply, physicalCoordinates_apply, cliffordEuclidean_flatten]
  change flattenEuclidean 8 3 (fun j => originalColour x d S hS hAb anchor
    (readout (actualTangentBasis g i z)
      (clifford ξ (frameDual (actualTangentBasis g i z) ξ) form) j)) = _
  rw [readout_clifford]
  apply congrArg (flattenEuclidean 8 3)
  exact cliffordSlots_map (originalColour x d S hS hAb anchor).toLinearEquiv.toLinearMap _ _

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P046RD02
