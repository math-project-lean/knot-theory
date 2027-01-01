import P046FiniteSymbol
import P046CompositionCalculus

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open MeasureTheory Filter Set FourierTransform
open scoped ENNReal Topology InnerProductSpace
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeFiniteFourier NativeCompactMultipliers NativeWeakJetFaithfulness
open P038.FourierWeightedReal P038.NegativeFourierDual P038.SignedFourier

namespace P046.SymbolOperator

local instance (d r : ℕ) : InnerProductSpace ℝ (Spectrum d r) :=
  InnerProductSpace.complexToReal
local instance (d r : ℕ) : InnerProductSpace ℝ (realSpectrum d r) :=
  @Submodule.innerProductSpace ℝ (Spectrum d r) _ _ _ (realSpectrum d r)

abbrev complexTest (d r : ℕ) (f : SignedTests.Test d r) := complexifySchwartz d r f
abbrev testFourier (d r : ℕ) (f : SignedTests.Test d r) :=
  (𝓕 (complexTest d r f) : SchwartzMap (NativeE d) (ComplexCoefficient r))

/-- The literal original positive-phase Fourier integral, now with its actual
finite matrix action bundled as a continuous linear map. -/
def originalOp {d r t : ℕ} (a : Symbol d r t) (f : SignedTests.Test d r)
    (x : NativeE d) : ComplexCoefficient t :=
  ∫ η, Composition.phase x η • a x η (testFourier d r f η)

def frequencyOp {d r t : ℕ} (a : Symbol d r t) (f : SignedTests.Test d r)
    (ξ : NativeE d) : ComplexCoefficient t :=
  ∫ η, spatialKernel a ξ η (testFourier d r f η)

theorem weight_mul_neg (d : ℕ) (s : ℤ) (ξ : NativeE d) :
    FourierWeights.weight s ξ * FourierWeights.weight (-s) ξ = 1 := by
  unfold FourierWeights.weight
  rw [← zpow_add₀ (FourierWeights.bracket_pos ξ).ne', add_neg_cancel, zpow_zero]

theorem weightedKernel_test_integral {d r t : ℕ} (s : ℤ) (a : Symbol d r t)
    (f : SignedTests.Test d r) (ξ : NativeE d) :
    (∫ η, weightedKernel s a ξ η ((SignedTests.testCoordinates d r s f).val η)) =
      FourierWeights.weight (s+1) ξ • frequencyOp a f ξ := by
  rw [frequencyOp, ← integral_smul]
  apply integral_congr_ae
  filter_upwards [SignedTests.testCoordinates_ae d r s f] with η hη
  rw [hη]
  change ((FourierWeights.weight (s+1) ξ * FourierWeights.weight (-s) η) •
    spatialKernel a ξ η) (FourierWeights.weight s η • testFourier d r f η) = _
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.map_smul_of_tower, smul_smul]
  rw [mul_assoc, mul_comm (FourierWeights.weight (-s) η), weight_mul_neg, mul_one]

theorem FiniteSymbol.operator_test_coordinate_ae {d r t : ℕ} {s : ℤ}
    (a : FiniteSymbol d r t s) (f : SignedTests.Test d r) :
    (fun ξ => (coordinates d t (s+1) (a.operator (SignedTests.insertion d r s f))).val ξ)
      =ᵐ[volume] (fun ξ => FourierWeights.weight (s+1) ξ • frequencyOp a.value f ξ) := by
  have h := a.operator_coordinate_ae (SignedTests.insertion d r s f)
  simp only [SignedTests.insertion_coordinates] at h
  exact h.trans (Eventually.of_forall fun ξ => weightedKernel_test_integral s a.value f ξ)

theorem FiniteSymbol.operator_test_field_ae {d r t : ℕ} {s : ℤ}
    (a : FiniteSymbol d r t s) (f : SignedTests.Test d r) :
    field d t (s+1) (a.operator (SignedTests.insertion d r s f)) =ᵐ[volume]
      frequencyOp a.value f := by
  filter_upwards [a.operator_test_coordinate_ae f] with ξ hξ
  unfold field
  rw [hξ]
  change FourierWeights.weight (-(s+1)) ξ •
    (FourierWeights.weight (s+1) ξ • frequencyOp a.value f ξ) = _
  rw [smul_smul, mul_comm, weight_mul_neg, one_smul]

/-- The real dual pairing is the real part of the same original complex L2
pairing; the restricted complex inner product is fixed by the E08 sector. -/
theorem sector_inner_complex (d r : ℕ) (z w : realSpectrum d r) :
    inner ℝ z w = (inner ℂ z.val w.val).re := by
  rw [Submodule.coe_inner]
  rfl

theorem FiniteSymbol.operator_distribution_frequency {d r t : ℕ} {s : ℤ}
    (a : FiniteSymbol d r t s) (f : SignedTests.Test d r) (g : SignedTests.Test d t) :
    SignedTests.distribution d t (s+1) (a.operator (SignedTests.insertion d r s f)) g =
      (∫ ξ, inner ℂ (frequencyOp a.value f ξ) (testFourier d t g ξ)).re := by
  rw [SignedTests.distribution_apply, sector_inner_complex, L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [a.operator_test_coordinate_ae f,
    SignedTests.testCoordinates_ae d t (-(s+1)) g] with ξ hF hG
  rw [hF,hG]
  change inner ℂ (FourierWeights.weight (s+1) ξ • frequencyOp a.value f ξ)
    (FourierWeights.weight (-(s+1)) ξ • testFourier d t g ξ) = _
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
    inner_smul_real_left, inner_smul_real_right, smul_smul, weight_mul_neg, one_smul]

/-- Same I07 matrix action, Fourier input and positive inverse phase. -/
theorem originalOp_matrix {d r : ℕ}
    (a : I07FourierCore.Point d → I07FourierCore.Point d → I07FourierCore.Mat r)
    (f : SignedTests.Test d r) (x : NativeE d) :
    originalOp (fun x η => Composition.action r (a x η)) f x =
      I07FourierCore.Op a (complexTest d r f) x := by
  unfold originalOp I07FourierCore.Op
  apply integral_congr_ae
  apply Eventually.of_forall
  intro η
  dsimp only
  rw [Composition.phase_readback, I07FourierCore.fourierInput_eq_schwartzFourier]
  rfl

end P046.SymbolOperator
