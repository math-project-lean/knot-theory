import KnotHolonomy.ContractRevision20261021.ScalarNativeJets
import KnotHolonomy.ContractRevision20261021.IntrinsicMetricNormContinuity

/-!
UNVERIFIED DRAFT. The ordinary real-line trivialization supplies the constant
fiber Gram matrix by identity, not by a new assumption about the scalar.
Thus the actual scalar native jet norm is continuous and bounded on every
genuinely compact base set. Positive normalization is derived on such a set.

This is the ordinary-patch component of a global weight estimate. The compact
ambient middle is not asserted compact in the deleted complement, and no
full normal-cover or product-end all-order bound is claimed in this module.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold InnerProductSpace

namespace KnotHolonomy.ContractRevision20261021.ScalarMetricCoordinates
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeFixedChartTensorAssembly
open KnotHolonomy.ContractRevision20261021.LocalMetricCoordinates
open KnotHolonomy.ContractRevision20261021.ScalarNativeJets
open KnotHolonomy.ContractRevision20261021.IntrinsicMetricNormContinuity

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [SecondCountableTopology M] [T2Space M]

theorem fixedTrivialFiberBasis_eq
    (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {r : ℕ} (b : Module.Basis (Fin r) ℝ F) (a x : M)
    (hx : x ∈ nativeTensorChartBase (n := n) F (V := Bundle.Trivial M F) a) :
    fixedFiberBasis F b a x hx = b := by
  ext i
  simp only [fixedFiberBasis,Module.Basis.map_apply]
  change ((Bundle.Trivial.trivialization M F).continuousLinearEquivAt
    ℝ x (Set.mem_univ x)).symm (b i) = b i
  rw [Bundle.Trivial.continuousLinearEquivAt_trivialization]
  rfl

theorem fixedTrivialFiberGram_constant
    (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {r : ℕ} (b : Module.Basis (Fin r) ℝ F) (a x : M)
    (hx : x ∈ nativeTensorChartBase (n := n) F (V := Bundle.Trivial M F) a) :
    basisFiberGram (fixedFiberBasis F b a x hx) = basisFiberGram b := by
  rw [fixedTrivialFiberBasis_eq]

variable (g : SmoothMetric (n := n) M)

theorem scalarJetNorm_continuous (f : M → ℝ)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ f) (j : ℕ) :
    Continuous (scalarJetNorm g f hf j) :=
  actualMetricTensor_norm_continuous ℝ g scalarBasis (basisFiberGram scalarBasis)
    (fixedTrivialFiberGram_constant ℝ scalarBasis) (scalarJet g f hf j).val
    (scalarJet_smooth g f hf j)

theorem scalarJetNorm_compact_bound (f : M → ℝ)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ f) (j : ℕ)
    (C : Set M) (hC : IsCompact C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q ∈ C, scalarJetNorm g f hf j q ≤ B :=
  actualMetricTensor_norm_compact_bound ℝ g scalarBasis (basisFiberGram scalarBasis)
    (fixedTrivialFiberGram_constant ℝ scalarBasis) (scalarJet g f hf j).val
    (scalarJet_smooth g f hf j) C hC

/-- Genuine compact-patch bound on the normalized SAME scalar jet. Strict
positivity discharges the reciprocal continuity; boundedness is a conclusion. -/
theorem normalizedScalarJetNorm_compact_bound (f : M → ℝ)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ f) (hpos : ∀ q, 0 < f q) (j : ℕ)
    (C : Set M) (hC : IsCompact C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q ∈ C,
      (f q)⁻¹ * scalarJetNorm g f hf j q ≤ B := by
  have hc : Continuous (fun q => (f q)⁻¹ * scalarJetNorm g f hf j q) :=
    (hf.continuous.inv₀ (fun q => (hpos q).ne')).mul (scalarJetNorm_continuous g f hf j)
  obtain ⟨B,hB⟩ := hC.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro q hq
  exact (le_abs_self _).trans ((hB q hq).trans (le_max_right _ _))

#print axioms fixedTrivialFiberBasis_eq
#print axioms fixedTrivialFiberGram_constant
#print axioms scalarJetNorm_continuous
#print axioms scalarJetNorm_compact_bound
#print axioms normalizedScalarJetNorm_compact_bound

end KnotHolonomy.ContractRevision20261021.ScalarMetricCoordinates
