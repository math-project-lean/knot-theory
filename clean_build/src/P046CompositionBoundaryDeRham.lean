import P046CompositionBoundaryDifferential
import P046CompositionBoundaryOperators

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096
open Set Function
open scoped ContDiff Topology BigOperators Matrix.Norms.Elementwise

namespace P046.BoundaryExteriorCoordinates

def realAdjointCLM (r : ℕ) :
    (EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r)) →L[ℝ]
      (EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r)) :=
  (ContinuousLinearMap.adjoint :
    (EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r)) ≃ₗᵢ⋆[ℝ]
      (EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r))).toContinuousLinearEquiv.toContinuousLinearMap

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

open P046.SymbolFourier
local notation "e₀" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "W" => normalizedExteriorLeading x d S hS side
local notation "B" => normalizedExteriorZero x d S hS hAb anchor side

/-- The actual metric formal adjoint of the normalized original exterior
operator, in divergence form. Its metric/density provenance is U d U⁻¹. -/
def normalizedCodifferential (i : (A).Chart)
    (u : (A).Model → EuclideanSpace ℝ (Fin 24)) (z : (A).Model) :
    EuclideanSpace ℝ (Fin 24) :=
  (B i z).adjoint (u z) -
    ∑ j : Fin 3, fderiv ℝ (fun y => (W i j y).adjoint (u y)) z (e₀ j)

def normalizedCodifferentialZero (i : (A).Chart) (z : (A).Model) :
    EuclideanSpace ℝ (Fin 24) →L[ℝ] EuclideanSpace ℝ (Fin 24) :=
  (B i z).adjoint - ∑ j : Fin 3, fderiv ℝ (fun y => (W i j y).adjoint) z (e₀ j)

/-- The full lower-order term keeps both frame/density derivatives from d,
its adjoint, and every derivative of the adjoint principal coefficient. -/
def boundaryDeRhamZero (i : (A).Chart) (z : (A).Model) :
    EuclideanSpace ℝ (Fin 24) →L[ℝ] EuclideanSpace ℝ (Fin 24) :=
  B i z + (B i z).adjoint - ∑ j : Fin 3, fderiv ℝ (fun y => (W i j y).adjoint) z (e₀ j)

def normalizedDeRham (i : (A).Chart)
    (u : (A).Model → EuclideanSpace ℝ (Fin 24)) (z : (A).Model) :
    EuclideanSpace ℝ (Fin 24) :=
  normalizedExterior x d S hS hAb anchor side i u z +
    normalizedCodifferential x d S hS hAb anchor side i u z

theorem normalizedExteriorLeading_sub_adjoint (i : (A).Chart) (j : Fin 3) (z : (A).Model) :
    W i j z - (W i j z).adjoint = cliffordEuclidean (fun k => actualTangentBasis g i z k j) :=
  wedgeEuclidean_sub_adjoint _

theorem normalizedExteriorLeading_adjoint_smooth (i : (A).Chart) (j : Fin 3) :
    ContDiffOn ℝ ∞ (fun z => (W i j z).adjoint) ((A).domain i) :=
  (realAdjointCLM 24).contDiff.comp_contDiffOn (normalizedExteriorLeading_smooth x d S hS side i j)

theorem boundaryDeRhamZero_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞ (boundaryDeRhamZero x d S hS hAb anchor side i) ((A).domain i) := by
  apply ((normalizedExteriorZero_smooth x d S hS hAb anchor side i).add
    ((realAdjointCLM 24).contDiff.comp_contDiffOn
      (normalizedExteriorZero_smooth x d S hS hAb anchor side i))).sub
  apply ContDiffOn.sum
  intro j _
  exact ((normalizedExteriorLeading_adjoint_smooth x d S hS side i j).fderiv_of_isOpen
    ((A).domain_open i) (by simp)).clm_apply contDiffOn_const

theorem normalizedCodifferential_coefficients (i : (A).Chart)
    (u : (A).Model → EuclideanSpace ℝ (Fin 24)) (z : (A).Model)
    (hz : z ∈ (A).domain i) (hu : DifferentiableAt ℝ u z) :
    normalizedCodifferential x d S hS hAb anchor side i u z =
      -(∑ j : Fin 3, (W i j z).adjoint (fderiv ℝ u z (e₀ j))) +
        normalizedCodifferentialZero x d S hS hAb anchor side i z (u z) := by
  have hpart (j : Fin 3) :
      fderiv ℝ (fun y => (W i j y).adjoint (u y)) z (e₀ j) =
        (W i j z).adjoint (fderiv ℝ u z (e₀ j)) +
          (fderiv ℝ (fun y => (W i j y).adjoint) z (e₀ j)) (u z) := by
    have hw := ((normalizedExteriorLeading_adjoint_smooth x d S hS side i j).contDiffAt
      (((A).domain_open i).mem_nhds hz)).differentiableAt (by simp)
    rw [fderiv_clm_apply hw hu]
    rfl
  simp only [normalizedCodifferential, hpart, Finset.sum_add_distrib,
    normalizedCodifferentialZero, sub_apply, sum_apply]
  abel

theorem normalizedDeRham_coefficients (i : (A).Chart)
    (u : (A).Model → EuclideanSpace ℝ (Fin 24)) (z : (A).Model)
    (hz : z ∈ (A).domain i) (hu : DifferentiableAt ℝ u z) :
    normalizedDeRham x d S hS hAb anchor side i u z =
      (∑ j : Fin 3, cliffordEuclidean (fun k => actualTangentBasis g i z k j)
        (fderiv ℝ u z (e₀ j))) + boundaryDeRhamZero x d S hS hAb anchor side i z (u z) := by
  rw [normalizedDeRham,
    normalizedExterior_coefficients x d S hS hAb anchor side i u z hz hu,
    normalizedCodifferential_coefficients x d S hS hAb anchor side i u z hz hu]
  simp_rw [← normalizedExteriorLeading_sub_adjoint x d S hS side i]
  simp only [sub_apply, Finset.sum_sub_distrib, boundaryDeRhamZero,
    normalizedCodifferentialZero, add_apply, sum_apply]
  abel

def boundaryDeRhamRealZero (i : (A).Chart) (z : (A).Model) :
    Matrix (Fin 24) (Fin 24) ℝ :=
  clmMatrix (boundaryDeRhamZero x d S hS hAb anchor side i z)

def boundaryDeRhamComplexZero (i : (A).Chart) (z : (A).Model) : I07FourierCore.Mat 24 :=
  I07FourierCore.complexifyMatrix (boundaryDeRhamRealZero x d S hS hAb anchor side i z)

theorem boundaryDeRhamRealZero_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞ (boundaryDeRhamRealZero x d S hS hAb anchor side i) ((A).domain i) :=
  clmMatrixCLM.contDiff.comp_contDiffOn (boundaryDeRhamZero_smooth x d S hS hAb anchor side i)

theorem boundaryDeRhamComplexZero_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞ (boundaryDeRhamComplexZero x d S hS hAb anchor side i) ((A).domain i) :=
  complexifyCLM.contDiff.comp_contDiffOn (boundaryDeRhamRealZero_smooth x d S hS hAb anchor side i)

/-- The actual normalized d+δ is precisely the already-used principal
matrix together with the complete proved zeroth-order matrix. -/
theorem normalizedDeRham_realDifferential (i : (A).Chart)
    (u : (A).Model → EuclideanSpace ℝ (Fin 24)) (z : (A).Model)
    (hz : z ∈ (A).domain i) (hu : DifferentiableAt ℝ u z) :
    normalizedDeRham x d S hS hAb anchor side i u z =
      P046.Composition.realDifferential (boundaryRealLeading x d S hS side i)
        (boundaryDeRhamRealZero x d S hS hAb anchor side i) u z := by
  rw [normalizedDeRham_coefficients x d S hS hAb anchor side i u z hz hu]
  simp only [P046.Composition.realDifferential, boundaryRealLeading, boundaryDeRhamRealZero,
    clmMatrix_action, EuclideanSpace.basisFun_apply]
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P046RD02
