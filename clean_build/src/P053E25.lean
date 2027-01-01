import OriginalLowFrequencyProfile
import GeometryOriginalSourceE25General
import BoundaryActualE25
import P046SignedTests

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open MeasureTheory Filter Set FourierTransform
open scoped Topology InnerProductSpace
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeFiniteFourier NativeCompactMultipliers NativeWeakJetFaithfulness
open P038.SignedFourier P038.FourierWeightedReal
open KnotHolonomy.ContractRevision20261125.P004.P033OriginalP004HighFrequencyCutoff

namespace P053.E25

local instance (d r : ℕ) : InnerProductSpace ℝ (Spectrum d r) :=
  InnerProductSpace.complexToReal
local instance (d r : ℕ) : InnerProductSpace ℝ (realSpectrum d r) :=
  @Submodule.innerProductSpace ℝ (Spectrum d r) _ _ _ (realSpectrum d r)

/-- The literal compact-frequency profile already fixed by E08/E11. -/
def cutoff (d : ℕ) (R : ℝ) (ξ : NativeE d) : ℝ :=
  1 - originalP004HighFrequencyCutoff d R ξ

def gainConstant (R : ℝ) (s : ℤ) : ℝ :=
  inverseBound (s+1) * Real.sqrt (1+(2*R)^2) * forwardBound s

theorem gainConstant_nonneg (R : ℝ) (s : ℤ) : 0 ≤ gainConstant R s := by
  exact mul_nonneg (mul_nonneg (inverseBound_nonneg _) (Real.sqrt_nonneg _))
    (forwardBound_nonneg _)

/-- Constructed from the original real Fourier theorem at every signed order. -/
def value (d r : ℕ) (R : ℝ) (hR : 0 < R) (s : ℤ) (u : Chart d r s) :
    Chart d r (s+1) :=
  (P038.OriginalLowFrequencyProfile.signed_gain d r R hR s u).choose

theorem value_bound (d r : ℕ) (R : ℝ) (hR : 0 < R) (s : ℤ) (u : Chart d r s) :
    ‖value d r R hR s u‖ ≤ gainConstant R s * ‖u‖ :=
  (P038.OriginalLowFrequencyProfile.signed_gain d r R hR s u).choose_spec.1

theorem value_field (d r : ℕ) (R : ℝ) (hR : 0 < R) (s : ℤ) (u : Chart d r s) :
    field d r (s+1) (value d r R hR s u) =ᵐ[volume]
      (fun ξ => cutoff d R ξ • field d r s u ξ) :=
  (P038.OriginalLowFrequencyProfile.signed_gain d r R hR s u).choose_spec.2

/-- A signed distribution is evaluated on the same unweighted real test,
including negative orders. This is the original E08 Fourier pairing. -/
theorem distribution_fourier (d r : ℕ) (s : ℤ) (u : Chart d r s)
    (g : P046.SignedTests.Test d r) :
    P046.SignedTests.distribution d r s u g =
      ∫ ξ, inner ℝ (field d r s u ξ)
        ((𝓕 (complexifySchwartz d r g) : SchwartzMap (NativeE d) (ComplexCoefficient r)) ξ) := by
  rw [P046.SignedTests.distribution_apply,P046.SignedTests.sector_inner_eq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [P046.SignedTests.testCoordinates_ae d r (-s) g] with ξ hg
  rw [hg]
  simp only [field,real_inner_smul_left,real_inner_smul_right]

theorem value_distribution (d r : ℕ) (R : ℝ) (hR : 0 < R) (s : ℤ)
    (u : Chart d r s) (g : P046.SignedTests.Test d r) :
    P046.SignedTests.distribution d r (s+1) (value d r R hR s u) g =
      ∫ ξ, inner ℝ (cutoff d R ξ • field d r s u ξ)
        ((𝓕 (complexifySchwartz d r g) : SchwartzMap (NativeE d) (ComplexCoefficient r)) ξ) := by
  rw [distribution_fourier]
  apply integral_congr_ae
  filter_upwards [value_field d r R hR s u] with ξ hξ
  rw [hξ]

theorem field_real_symmetry (d r : ℕ) (s : ℤ) (u : Chart d r s) :
    (fun ξ => coefficientConjugate r (field d r s u (-ξ))) =ᵐ[volume]
      field d r s u := by
  filter_upwards [P038.WeightedLowFrequency.spectrum_symmetry_ae d r (coordinates d r s u)]
    with ξ hξ
  simp only [field,map_smul,P038.WeightedLowFrequency.weight_even]
  rw [hξ]

theorem value_real_symmetry (d r : ℕ) (R : ℝ) (hR : 0 < R) (s : ℤ)
    (u : Chart d r s) :
    (fun ξ => coefficientConjugate r (field d r (s+1) (value d r R hR s u) (-ξ))) =ᵐ[volume]
      field d r (s+1) (value d r R hR s u) :=
  field_real_symmetry d r (s+1) (value d r R hR s u)

/-- The zero output at s=-1 is the literal original unweighted Fourier image. -/
theorem negativeOne_zero (d r : ℕ) (R : ℝ) (hR : 0 < R) (u : Chart d r (-1)) :
    (fun ξ => realCoefficientFourier d r
      (completedWeakSlot d r 0 (zeroJetIndex d 0) (value d r R hR (-1) u)) ξ) =ᵐ[volume]
      (fun ξ => cutoff d R ξ • field d r (-1) u ξ) :=
  (nonnegative_field_original d r 0 (value d r R hR (-1) u)).symm.trans
    (value_field d r R hR (-1) u)

/-- The finite contract window is included without changing any original k. -/
theorem all_contract_orders (d r k : ℕ) (R : ℝ) (hR : 0 < R) (s : ℤ)
    (_hs : 1-(k:ℤ) ≤ s ∧ s ≤ (k:ℤ)+2) (u : Chart d r s) :
    ‖value d r R hR s u‖ ≤ gainConstant R s * ‖u‖ ∧
    ∀ g : P046.SignedTests.Test d r,
      P046.SignedTests.distribution d r (s+1) (value d r R hR s u) g =
        ∫ ξ, inner ℝ (cutoff d R ξ • field d r s u ξ)
          ((𝓕 (complexifySchwartz d r g) : SchwartzMap (NativeE d) (ComplexCoefficient r)) ξ) :=
  ⟨value_bound d r R hR s u,value_distribution d r R hR s u⟩

end P053.E25
