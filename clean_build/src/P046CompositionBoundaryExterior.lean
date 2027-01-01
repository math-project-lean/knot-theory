import P046CompositionBoundaryFrame
import P046CompositionBoundaryWedge

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 200000
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
open Set Function
open scoped ContDiff Topology BigOperators

namespace P046.BoundaryExteriorCoordinates
open P046.ExteriorSymbol
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem linear_basis_split (b : Module.Basis (Fin 3) ℝ E) (L : E →L[ℝ] V) :
    L = ∑ j : Fin 3, (coord b j).smulRight (L (b j)) := by
  ext v : 1
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply]
  change L v = ∑ j, b.repr v j • L (b j)
  calc
    L v = L (∑ j, b.repr v j • b j) := congrArg L (b.sum_repr v).symm
    _ = _ := by simp only [map_sum, map_smul]

theorem extDeriv_basis (b : Module.Basis (Fin 3) ℝ E) {q : ℕ}
    (u : E → E [⋀^Fin q]→L[ℝ] V) (z : E) :
    extDeriv u z = ∑ j : Fin 3, wedge (coord b j) (fderiv ℝ u z (b j)) := by
  unfold extDeriv
  conv_lhs => rw [linear_basis_split b (fderiv ℝ u z)]
  change (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E V)
    (∑ j, (coord b j).smulRight (fderiv ℝ u z (b j))) = _
  rw [map_sum]
  rfl

end P046.BoundaryExteriorCoordinates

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

local notation "b₀" => (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
local notation "e₀" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- Reconstruction of each actual exterior degree from the fixed original
physical coordinates, as an actual continuous linear map. -/
def fixedDecodeDegree (q : ℕ) :
    EuclideanSpace ℝ (Fin 24) →L[ℝ] NativeAlternating 3 q F0 :=
  ((LinearMap.proj q).comp (fixedCoordinates x d S hS hAb anchor side).symm.toLinearMap).toContinuousLinearMap

def fixedCovector (j : Fin 3) : (A).Model →L[ℝ] ℝ := coord b₀ j

@[simp] theorem fixedCovector_apply (j : Fin 3) (v : (A).Model) :
    fixedCovector x d S hS side j v = v j := rfl

/-- Literal original P037 localExterior in every degree, in its original
InitialFibre and original flat reference connection. -/
def localFullExterior (u : (A).Model → EuclideanSpace ℝ (Fin 24)) (z : (A).Model) :
    ActualGraded x d S hS hAb anchor side
  | 0 => 0
  | q+1 => localExterior x d S hS hAb anchor 3 q
      (fun y => fixedDecodeDegree x d S hS hAb anchor side q (u y)) z

theorem localFullExterior_degree (q : ℕ) (u : (A).Model → EuclideanSpace ℝ (Fin 24))
    (z : (A).Model) :
    localFullExterior x d S hS hAb anchor side u z (q+1) =
      localExterior x d S hS hAb anchor 3 q
        (fun y => fixedDecodeDegree x d S hS hAb anchor side q (u y)) z := rfl

def fixedExteriorCoefficient (j : Fin 3) :
    EuclideanSpace ℝ (Fin 24) →L[ℝ] EuclideanSpace ℝ (Fin 24) :=
  wedgeEuclidean (fun k => fixedCovector x d S hS side j (e₀ k))

theorem fixedCoordinates_wedge (ξ : (A).Model →L[ℝ] ℝ)
    (form : ActualGraded x d S hS hAb anchor side) :
    fixedCoordinates x d S hS hAb anchor side (gradedWedge ξ form) =
      wedgeEuclidean (fun j => ξ (e₀ j)) (fixedCoordinates x d S hS hAb anchor side form) := by
  change flattenEuclidean 8 3 (fun j => originalColour x d S hS hAb anchor
    (readout b₀ (gradedWedge ξ form) j)) =
    wedgeEuclidean (fun j => ξ (e₀ j))
      (flattenEuclidean 8 3 (fun j => originalColour x d S hS hAb anchor (readout b₀ form j)))
  rw [readout_gradedWedge, wedgeEuclidean_flatten]
  apply congrArg (flattenEuclidean 8 3)
  exact wedgeSlots_map (originalColour x d S hS hAb anchor).toLinearEquiv.toLinearMap _ _

theorem physicalCoordinates_wedge (i : (A).Chart) (z : (A).Model)
    (ξ : (A).Model →L[ℝ] ℝ) (form : ActualGraded x d S hS hAb anchor side) :
    physicalCoordinates x d S hS hAb anchor side i z (gradedWedge ξ form) =
      wedgeEuclidean (fun j => ξ (actualTangentBasis g i z j))
        (physicalCoordinates x d S hS hAb anchor side i z form) := by
  rw [physicalCoordinates_apply, physicalCoordinates_apply, wedgeEuclidean_flatten]
  rw [readout_gradedWedge]
  apply congrArg (flattenEuclidean 8 3)
  exact wedgeSlots_map (originalColour x d S hS hAb anchor).toLinearEquiv.toLinearMap _ _

/-- The exact original exterior derivative is first order in the fixed
coordinates, with no artificial zeroth-order term in the flat frame. -/
theorem localFullExterior_firstJet (u : (A).Model → EuclideanSpace ℝ (Fin 24))
    (z : (A).Model) (hu : DifferentiableAt ℝ u z) :
    localFullExterior x d S hS hAb anchor side u z =
      ∑ j : Fin 3, gradedWedge (fixedCovector x d S hS side j)
        ((fixedCoordinates x d S hS hAb anchor side).symm (fderiv ℝ u z (e₀ j))) := by
  funext q
  cases q with
  | zero => simp [localFullExterior, gradedWedge]
  | succ q =>
      change localExterior x d S hS hAb anchor 3 q
        (fun y => fixedDecodeDegree x d S hS hAb anchor side q (u y)) z = _
      unfold localExterior
      rw [extDeriv_basis b₀]
      simp only [Finset.sum_apply, gradedWedge]
      have hd : fderiv ℝ (fun y => fixedDecodeDegree x d S hS hAb anchor side q (u y)) z =
          (fixedDecodeDegree x d S hS hAb anchor side q).comp (fderiv ℝ u z) :=
        ((fixedDecodeDegree x d S hS hAb anchor side q).hasFDerivAt.comp z hu.hasFDerivAt).fderiv
      apply Finset.sum_congr rfl
      intro j _
      apply congrArg (wedge (coord b₀ j))
      exact congrArg (fun L : (A).Model →L[ℝ] NativeAlternating 3 q F0 => L (e₀ j)) hd

def fixedExterior (u : (A).Model → EuclideanSpace ℝ (Fin 24)) (z : (A).Model) :
    EuclideanSpace ℝ (Fin 24) :=
  fixedCoordinates x d S hS hAb anchor side (localFullExterior x d S hS hAb anchor side u z)

theorem fixedExterior_coefficients (u : (A).Model → EuclideanSpace ℝ (Fin 24))
    (z : (A).Model) (hu : DifferentiableAt ℝ u z) :
    fixedExterior x d S hS hAb anchor side u z =
      ∑ j : Fin 3, fixedExteriorCoefficient x d S hS side j (fderiv ℝ u z (e₀ j)) := by
  rw [fixedExterior, localFullExterior_firstJet x d S hS hAb anchor side u z hu, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [fixedCoordinates_wedge, LinearEquiv.apply_symm_apply]
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P046RD02
