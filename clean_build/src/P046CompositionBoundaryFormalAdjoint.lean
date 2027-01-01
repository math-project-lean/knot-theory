import P046CompositionBoundaryDeRham
import P046CompositionBoundaryMetric
import P046CutoffTransposeReadback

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
open Set Function MeasureTheory Filter
open scoped ContDiff Topology BigOperators

namespace P046.BoundaryExteriorCoordinates
variable {E V : Type*} [TopologicalSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem tsupport_clm_apply_subset_right (C : E → V →L[ℝ] V) (u : E → V) :
    tsupport (fun z => C z (u z)) ⊆ tsupport u := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro z hz
  by_contra h
  exact hz (by
    change C z (u z) = 0
    rw [image_eq_zero_of_notMem_tsupport h, map_zero])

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

open P038.Cutoffs
local notation "e₀" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "U" => fullNormalization x d S hS hAb anchor side
local notation "Vinv" => fullNormalizationInverse x d S hS hAb anchor side
local notation "W" => normalizedExteriorLeading x d S hS side
local notation "B" => normalizedExteriorZero x d S hS hAb anchor side

theorem normalizedCodifferential_support (i : (A).Chart)
    (v : (A).Model → EuclideanSpace ℝ (Fin 24)) :
    tsupport (normalizedCodifferential x d S hS hAb anchor side i v) ⊆ tsupport v := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro z hz
  by_contra h
  have hv : v z = 0 := image_eq_zero_of_notMem_tsupport h
  have hd (j : Fin 3) : fderiv ℝ (fun y => (W i j y).adjoint (v y)) z (e₀ j) = 0 := by
    have hnot : z ∉ tsupport
        (fun y => fderiv ℝ (fun w => (W i j w).adjoint (v w)) y (e₀ j)) := by
      intro hmem
      exact h ((tsupport_clm_apply_subset_right (fun y => (W i j y).adjoint) v)
        ((tsupport_fderiv_apply_subset ℝ (e₀ j)) hmem))
    exact image_eq_zero_of_notMem_tsupport
      (f := fun y => fderiv ℝ (fun w => (W i j w).adjoint (v w)) y (e₀ j)) hnot
  exact hz (by simp only [normalizedCodifferential, hv, map_zero, hd, Finset.sum_const_zero, sub_zero])

/-- Integration by parts for the actual normalized original d and its
full divergence-form adjoint, on the original real chart tests. -/
theorem normalizedExterior_integral_codifferential (i : (A).Chart) {K : Set (A).Model}
    (c : NestedCutoffs A i K)
    (u : (A).Model → EuclideanSpace ℝ (Fin 24)) (hu : Differentiable ℝ u)
    (hdu : Continuous (fderiv ℝ u))
    (v : P046.LocalTranspose.Test 3 24) (hv : tsupport v ⊆ c.middle.carrier) :
    (∫ z, inner ℝ (normalizedExterior x d S hS hAb anchor side i u z) (v z)) =
      ∫ z, inner ℝ (u z) (normalizedCodifferential x d S hS hAb anchor side i v z) := by
  have he (z : (A).Model) :
      inner ℝ (normalizedExterior x d S hS hAb anchor side i u z) (v z) =
        inner ℝ (P046.LocalTranspose.originalDifferential («A» := A) (W i) (B i) u z) (v z) := by
    by_cases hz : z ∈ (A).domain i
    · rw [normalizedExterior_coefficients x d S hS hAb anchor side i u z hz (hu z)]
      simp only [P046.LocalTranspose.originalDifferential, EuclideanSpace.basisFun_apply]
      rfl
    · have hv0 : v z = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hz (c.middle.carrier_subset (hv h)))
      simp only [hv0, inner_zero_right]
  have ht (z : (A).Model) :
      P046.LocalTranspose.originalFormalTranspose («A» := A) (W i) (B i) v z =
        normalizedCodifferential x d S hS hAb anchor side i v z := by
    simp only [P046.LocalTranspose.originalFormalTranspose, normalizedCodifferential,
      EuclideanSpace.basisFun_apply]
    rfl
  calc
    _ = ∫ z, inner ℝ (P046.LocalTranspose.originalDifferential («A» := A) (W i) (B i) u z) (v z) :=
      integral_congr_ae (Eventually.of_forall he)
    _ = ∫ z, inner ℝ (u z) (P046.LocalTranspose.originalFormalTranspose («A» := A) (W i) (B i) v z) :=
      P046.LocalTranspose.integral_original_differential_formalTranspose c (W i)
        (normalizedExteriorLeading_smooth x d S hS side i) (B i)
        (normalizedExteriorZero_smooth x d S hS hAb anchor side i) u hu hdu v hv
    _ = _ := integral_congr_ae (Eventually.of_forall fun z =>
      congrArg (inner ℝ (u z)) (ht z))

/-- Codifferential back in the actual original physical tensor coordinates.
The metric pairing theorem below verifies its defining formal-adjoint law. -/
def originalMetricCodifferential (i : (A).Chart)
    (u : (A).Model → EuclideanSpace ℝ (Fin 24)) (z : (A).Model) :
    EuclideanSpace ℝ (Fin 24) :=
  Vinv i z (normalizedCodifferential x d S hS hAb anchor side i (fun y => U i y (u y)) z)

def originalMetricDeRham (i : (A).Chart)
    (u : (A).Model → EuclideanSpace ℝ (Fin 24)) (z : (A).Model) :
    EuclideanSpace ℝ (Fin 24) :=
  fixedExterior x d S hS hAb anchor side u z +
    originalMetricCodifferential x d S hS hAb anchor side i u z

theorem normalization_inverse_field (i : (A).Chart)
    (u : (A).Model → EuclideanSpace ℝ (Fin 24)) (hu : tsupport u ⊆ (A).domain i) :
    (fun z => U i z (Vinv i z (u z))) = u := by
  funext z
  by_cases hz : z ∈ (A).domain i
  · exact fullNormalization_inverse x d S hS hAb anchor side i z hz (u z)
  · have h0 : u z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (hu h))
    simp only [h0, map_zero]

theorem originalMetricCodifferential_readback (i : (A).Chart)
    (v : (A).Model → EuclideanSpace ℝ (Fin 24)) (hv : tsupport v ⊆ (A).domain i)
    (z : (A).Model) :
    originalMetricCodifferential x d S hS hAb anchor side i (fun y => Vinv i y (v y)) z =
      Vinv i z (normalizedCodifferential x d S hS hAb anchor side i v z) := by
  unfold originalMetricCodifferential
  rw [normalization_inverse_field x d S hS hAb anchor side i v hv]

/-- Actual original d+δ, transported by the exact original unitary
normalization, is the full coefficient operator used by E17--E24. -/
theorem originalMetricDeRham_readback (i : (A).Chart)
    (v : (A).Model → EuclideanSpace ℝ (Fin 24)) (hv : tsupport v ⊆ (A).domain i)
    (z : (A).Model) (hz : z ∈ (A).domain i) :
    U i z (originalMetricDeRham x d S hS hAb anchor side i (fun y => Vinv i y (v y)) z) =
      normalizedDeRham x d S hS hAb anchor side i v z := by
  rw [originalMetricDeRham, map_add,
    originalMetricCodifferential_readback x d S hS hAb anchor side i v hv z,
    fullNormalization_inverse x d S hS hAb anchor side i z hz]
  rfl

theorem originalBoundaryPairing_zero_right (i : (A).Chart) (z : (A).Model)
    (a : EuclideanSpace ℝ (Fin 24)) :
    originalBoundaryPairing x d S hS hAb anchor side i z a 0 = 0 := by
  simp [originalBoundaryPairing, gradedMetricPairing, readout, Fin.sum_univ_succ]

/-- The literal original boundary density and full exterior metric satisfy
the d/δ adjoint law. The left operator is P037's exact localExterior in all
degrees, and the right operator is the constructed physical codifferential. -/
theorem original_metric_d_delta_adjoint (i : (A).Chart) {K : Set (A).Model}
    (c : NestedCutoffs A i K)
    (u : (A).Model → EuclideanSpace ℝ (Fin 24)) (hu : Differentiable ℝ u)
    (hdu : Continuous (fderiv ℝ u))
    (v : P046.LocalTranspose.Test 3 24) (hv : tsupport v ⊆ c.middle.carrier) :
    (∫ z, originalBoundaryPairing x d S hS hAb anchor side i z
      (fixedExterior x d S hS hAb anchor side (fun y => Vinv i y (u y)) z)
      (Vinv i z (v z))) =
      ∫ z, originalBoundaryPairing x d S hS hAb anchor side i z
        (Vinv i z (u z))
        (originalMetricCodifferential x d S hS hAb anchor side i (fun y => Vinv i y (v y)) z) := by
  have hvU : tsupport v ⊆ (A).domain i := hv.trans c.middle.carrier_subset
  have hdU : tsupport (normalizedCodifferential x d S hS hAb anchor side i v) ⊆ (A).domain i :=
    (normalizedCodifferential_support x d S hS hAb anchor side i v).trans hvU
  have hleft (z : (A).Model) :
      originalBoundaryPairing x d S hS hAb anchor side i z
        (fixedExterior x d S hS hAb anchor side (fun y => Vinv i y (u y)) z) (Vinv i z (v z)) =
        inner ℝ (normalizedExterior x d S hS hAb anchor side i u z) (v z) := by
    by_cases hz : z ∈ (A).domain i
    · rw [← fullNormalization_inner x d S hS hAb anchor side i z hz,
        fullNormalization_inverse x d S hS hAb anchor side i z hz]
      rfl
    · have hv0 : v z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (hvU h))
      simp only [hv0, map_zero, originalBoundaryPairing_zero_right, inner_zero_right]
  have hright (z : (A).Model) :
      originalBoundaryPairing x d S hS hAb anchor side i z (Vinv i z (u z))
        (originalMetricCodifferential x d S hS hAb anchor side i (fun y => Vinv i y (v y)) z) =
        inner ℝ (u z) (normalizedCodifferential x d S hS hAb anchor side i v z) := by
    rw [originalMetricCodifferential_readback x d S hS hAb anchor side i v hvU z]
    by_cases hz : z ∈ (A).domain i
    · exact originalBoundaryPairing_inverse x d S hS hAb anchor side i z hz _ _
    · have hd0 : normalizedCodifferential x d S hS hAb anchor side i v z = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hz (hdU h))
      simp only [hd0, map_zero, originalBoundaryPairing_zero_right, inner_zero_right]
  calc
    _ = ∫ z, inner ℝ (normalizedExterior x d S hS hAb anchor side i u z) (v z) :=
      integral_congr_ae (Eventually.of_forall hleft)
    _ = ∫ z, inner ℝ (u z) (normalizedCodifferential x d S hS hAb anchor side i v z) :=
      normalizedExterior_integral_codifferential x d S hS hAb anchor side i c u hu hdu v hv
    _ = _ := integral_congr_ae (Eventually.of_forall fun z => (hright z).symm)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P046RD02
