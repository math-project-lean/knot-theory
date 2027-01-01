import P046CompositionPhysical
import I07OriginalCoverWeight
import I07ClosedCoefficientFourierReadback
import GeometryRetainedAdjoint

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Set Function
open scoped ContDiff Topology BigOperators Matrix.Norms.Elementwise

namespace P046.WeightConjugation
open I07FirstOrderTransport

variable {d : ℕ} {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The original adjoint direction is phi P-dagger phi-inverse. Its complete
zero-order term includes one logarithmic weight derivative in addition to
the already present frame, density, colour and tangent-connection terms. -/
def zero (C : Fin d → Point d → E →L[ℝ] F)
    (C₀ : Point d → E →L[ℝ] F) (φ : Point d → ℝ) (x : Point d) : E →L[ℝ] F :=
  C₀ x - ∑ j, ((φ x)⁻¹ * coordinateDerivative φ j x) • C j x

theorem unweighted_leading_id (C : Fin d → Point d → E →L[ℝ] F)
    (j : Fin d) (x : Point d) :
    leading (fun _ => ContinuousLinearMap.id ℝ F) C
      (fun _ => ContinuousLinearMap.id ℝ E) j x = C j x := by
  ext v
  rfl

theorem unweighted_zero_id (C : Fin d → Point d → E →L[ℝ] F)
    (C₀ : Point d → E →L[ℝ] F) (x : Point d) :
    zeroOrder (fun _ => ContinuousLinearMap.id ℝ F) C C₀
      (fun _ => ContinuousLinearMap.id ℝ E) x = C₀ x := by
  simp only [zeroOrder, coordinateDerivative, fderiv_const_apply, zero_apply,
    ContinuousLinearMap.comp_zero, Finset.sum_const_zero, add_zero,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]

theorem zero_readback (C : Fin d → Point d → E →L[ℝ] F)
    (C₀ : Point d → E →L[ℝ] F) (φ : Point d → ℝ) (x : Point d)
    (hφ : DifferentiableAt ℝ φ x) (hne : φ x ≠ 0) :
    zeroOrder (weightedOutput φ (fun _ => ContinuousLinearMap.id ℝ F)) C C₀
      (weightedInverseInput φ (fun _ => ContinuousLinearMap.id ℝ E)) x = zero C C₀ φ x := by
  rw [weighted_zeroOrder_eq φ _ C C₀ _ x hφ hne (differentiableAt_const (ContinuousLinearMap.id ℝ E)),
    unweighted_zero_id]
  simp only [zero, unweighted_leading_id]

theorem differential_readback (C : Fin d → Point d → E →L[ℝ] F)
    (C₀ : Point d → E →L[ℝ] F) (φ : Point d → ℝ) (u : Point d → E) (x : Point d)
    (hφ : DifferentiableAt ℝ φ x) (hne : φ x ≠ 0) (hu : DifferentiableAt ℝ u x) :
    φ x • differential C C₀ (fun y => (φ y)⁻¹ • u y) x =
      differential C (zero C C₀ φ) u x := by
  have h := weighted_differential_localization φ (fun _ => ContinuousLinearMap.id ℝ F)
    C C₀ (fun _ => ContinuousLinearMap.id ℝ E) u x hφ hne (differentiableAt_const (ContinuousLinearMap.id ℝ E)) hu
  simp only [ContinuousLinearMap.id_apply] at h
  simp only [differential] at h ⊢
  rw [zero_readback C C₀ φ x hφ hne] at h
  simp only [weighted_leading_eq φ _ C _ _ x hne, unweighted_leading_id] at h
  exact h

theorem zero_smooth {U : Set (Point d)} (hU : IsOpen U)
    (C : Fin d → Point d → E →L[ℝ] F) (C₀ : Point d → E →L[ℝ] F)
    (φ : Point d → ℝ) (hC : ∀ j, ContDiffOn ℝ ∞ (C j) U)
    (hC₀ : ContDiffOn ℝ ∞ C₀ U) (hφ : ContDiffOn ℝ ∞ φ U)
    (hne : ∀ x ∈ U, φ x ≠ 0) : ContDiffOn ℝ ∞ (zero C C₀ φ) U := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ φ) U := hφ.fderiv_of_isOpen hU (by simp)
  apply hC₀.sub
  apply ContDiffOn.sum
  intro j _
  exact ((hφ.inv hne).mul (hd.clm_apply contDiffOn_const)).smul (hC j)

end P046.WeightConjugation

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P046Physical
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ASDNormalConventions ASDCharacteristicNumbers
open P026OriginalContext GG28Construction P030ExactHodge NativeFiniteJets
open P038Geometry P038Commutator P046.SymbolFourier I07FirstOrderTransport

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "A" => Q.D7.native
local notation "C" => originalAdjointCoefficient x d n S hS hAb pos anchor hn Q hReduction
local notation "Z" => originalAdjointZeroCoefficient x d n S hS hAb pos anchor hn Q hReduction

def originalWeightedAdjoint (i : (A).Chart) (φ : E4 → ℝ)
    (v : E4 → EuclideanSpace ℝ (Fin 12)) (z : E4) : EuclideanSpace ℝ (Fin 12) :=
  φ z • originalLocalizedAdjoint x d n S hS hAb pos anchor hn Q hReduction i
    (fun y => (φ y)⁻¹ • v y) z

def originalWeightedRealZero (i : (A).Chart) (φ : E4 → ℝ) (z : E4) :
    Matrix (Fin 12) (Fin 12) ℝ :=
  clmMatrix (P046.WeightConjugation.zero (C i) (Z i) φ z)

theorem originalWeightedRealZero_expanded (i : (A).Chart) (φ : E4 → ℝ) (z : E4) :
    originalWeightedRealZero x d n S hS hAb pos anchor hn Q hReduction i φ z =
      originalRealZero x d n S hS hAb pos anchor hn Q hReduction i z -
        ∑ j : Fin 4, ((φ z)⁻¹ * coordinateDerivative φ j z) •
          originalRealLeading x d n S hS hAb pos anchor hn Q hReduction i j z := by
  change clmMatrixCLM ((Z i z) - ∑ j, ((φ z)⁻¹ * coordinateDerivative φ j z) • (C i j z)) = _
  rw [map_sub,map_sum]
  simp only [map_smul]
  rfl

theorem originalWeightedRealZero_smooth (i : (A).Chart) (φ : E4 → ℝ)
    (hφ : ContDiffOn ℝ ∞ φ ((A).domain i))
    (hne : ∀ z ∈ (A).domain i, φ z ≠ 0) :
    ContDiffOn ℝ ∞
      (originalWeightedRealZero x d n S hS hAb pos anchor hn Q hReduction i φ)
      ((A).domain i) :=
  clmMatrixCLM.contDiff.comp_contDiffOn (P046.WeightConjugation.zero_smooth
    ((A).domain_open i) (C i) (Z i) φ
    (originalAdjointCoefficient_smooth x d n S hS hAb pos anchor hn Q hReduction i)
    (originalAdjointZeroCoefficient_smooth x d n S hS hAb pos anchor hn Q hReduction i)
    hφ hne)

/-- The corrected coefficient expression is the literal original-weight
conjugation of the same native normalized adjoint, with its density retained. -/
theorem originalWeightedAdjoint_coefficients (i : (A).Chart) (φ : E4 → ℝ)
    (v : E4 → EuclideanSpace ℝ (Fin 12)) (z : E4) (hz : z ∈ (A).domain i)
    (hφ : DifferentiableAt ℝ φ z) (hne : φ z ≠ 0) (hv : DifferentiableAt ℝ v z) :
    originalWeightedAdjoint x d n S hS hAb pos anchor hn Q hReduction i φ v z =
      P046.Composition.realDifferential
        (originalRealLeading x d n S hS hAb pos anchor hn Q hReduction i)
        (originalWeightedRealZero x d n S hS hAb pos anchor hn Q hReduction i φ) v z := by
  have hwv : DifferentiableAt ℝ (fun y => (φ y)⁻¹ • v y) z := (hφ.inv hne).smul hv
  rw [originalWeightedAdjoint, originalLocalizedAdjoint_coefficients
    x d n S hS hAb pos anchor hn Q hReduction i (fun y => (φ y)⁻¹ • v y) z hz hwv]
  have h := P046.WeightConjugation.differential_readback (C i) (Z i) φ v z hφ hne hv
  simpa only [differential, coordinateDerivative, P046.Composition.realDifferential,
    originalRealLeading, originalWeightedRealZero, clmMatrix_action, EuclideanSpace.basisFun_apply]
    using h

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P046Physical
