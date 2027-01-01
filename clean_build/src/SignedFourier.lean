import NegativeFourierDual
import WeightedLowFrequency

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open scoped Topology ENNReal BigOperators InnerProductSpace
open MeasureTheory
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeFiniteFourier NativeCompactMultipliers NativeWeakJetFaithfulness
open P038.FourierWeightedReal P038.NegativeFourierDual

namespace P038.SignedFourier

local instance (d r : ℕ) : InnerProductSpace ℝ (Spectrum d r) :=
  InnerProductSpace.complexToReal
local instance (d r : ℕ) : InnerProductSpace ℝ (realSpectrum d r) :=
  @Submodule.innerProductSpace ℝ (Spectrum d r) _ _ _ (realSpectrum d r)

/-- Nonnegative orders are the original graph completions; negative orders are
their literal real continuous duals, with their original operator norms. -/
def Chart (d r : ℕ) : ℤ → Type
  | .ofNat m => SchwartzGraphCompletion d r m
  | .negSucc m => Negative d r (m+1)

instance chartNormedAddCommGroup (d r : ℕ) (s : ℤ) : NormedAddCommGroup (Chart d r s) := by
  cases s <;> dsimp [Chart] <;> infer_instance

instance chartNormedSpace (d r : ℕ) (s : ℤ) : NormedSpace ℝ (Chart d r s) := by
  cases s <;> dsimp [Chart] <;> infer_instance

instance chartComplete (d r : ℕ) (s : ℤ) : CompleteSpace (Chart d r s) := by
  cases s <;> dsimp [Chart] <;> infer_instance

/-- The same E08 real sector in every signed order, obtained from proved E10/E11. -/
def coordinates (d r : ℕ) (s : ℤ) : Chart d r s ≃L[ℝ] realSpectrum d r := by
  cases s with
  | ofNat m => exact realSpectrumEquiv d r m
  | negSucc m => exact realDualEquiv d r (m+1)

def forwardBound : ℤ → ℝ
  | .ofNat m => forwardConstant m
  | .negSucc m => inverseConstant (m+1)

def inverseBound : ℤ → ℝ
  | .ofNat m => inverseConstant m
  | .negSucc m => forwardConstant (m+1)

theorem forwardBound_nonneg (s : ℤ) : 0 ≤ forwardBound s := by
  cases s <;> exact Real.sqrt_nonneg _

theorem inverseBound_nonneg (s : ℤ) : 0 ≤ inverseBound s := by
  cases s <;> exact Real.sqrt_nonneg _

theorem coordinate_bounds (d r : ℕ) (s : ℤ) (u : Chart d r s) :
    ‖coordinates d r s u‖ ≤ forwardBound s * ‖u‖ ∧
      ‖u‖ ≤ inverseBound s * ‖coordinates d r s u‖ := by
  cases s with
  | ofNat m => exact weightedCompletion_bounds d r m u
  | negSucc m => exact ⟨representative_norm_bound d r (m+1) u,dual_norm_bound d r (m+1) u⟩

abbrev weight {d : ℕ} (s : ℤ) (ξ : NativeE d) := WeightedLowFrequency.weight s ξ

/-- The Fourier amplitude of the same signed distribution. It is not required
to be unweighted L2 at negative order. -/
def field (d r : ℕ) (s : ℤ) (u : Chart d r s) (ξ : NativeE d) : ComplexCoefficient r :=
  weight (-s) ξ • (coordinates d r s u).val ξ

theorem weighted_field (d r : ℕ) (s : ℤ) (u : Chart d r s) (ξ : NativeE d) :
    weight s ξ • field d r s u ξ = (coordinates d r s u).val ξ := by
  unfold field weight WeightedLowFrequency.weight
  rw [← mul_smul,← zpow_add₀ (WeightedLowFrequency.radius_pos ξ).ne',add_neg_cancel,
    zpow_zero,one_smul]

theorem field_weighted_memLp (d r : ℕ) (s : ℤ) (u : Chart d r s) :
    MemLp (fun ξ => weight s ξ • field d r s u ξ) 2 (volume : Measure (NativeE d)) := by
  simpa only [weighted_field] using Lp.memLp (coordinates d r s u).val

theorem nonnegative_field_original (d r m : ℕ) (u : Chart d r (m : ℤ)) :
    field d r (m : ℤ) u =ᵐ[volume]
      (fun ξ => realCoefficientFourier d r (completedWeakSlot d r m (zeroJetIndex d m) u) ξ) := by
  have h := inverseWeight_ae d r m (weightedCompletion d r m u).val
  rw [inverseWeight_completed] at h
  filter_upwards [h] with ξ hξ
  change weight (-(m : ℤ)) ξ • (weightedCompletion d r m u).val ξ = _
  rw [hξ]
  congr 1
  simp only [weight,WeightedLowFrequency.weight,FourierWeightedReal.weight,zpow_neg,zpow_natCast]

theorem negative_original_test_readback (d r m : ℕ)
    (T : Chart d r (.negSucc m)) (f : SchwartzGraphCore d r (m+1)) :
    (show Negative d r (m+1) from T) (f : SchwartzGraphCompletion d r (m+1)) =
      inner ℝ ((realSpectrumFourier d r).symm (coordinates d r (.negSucc m) T))
        ((realSpectrumFourier d r).symm (weightedCore d r (m+1) f)) := by
  have h := originalSchwartz_distribution_readback d r (m+1) T f
  rw [h]
  exact ((realSpectrumFourier d r).symm.inner_map_map _ _).symm

/-- Actual E11 to E25 call: the original low-frequency theorem is applied at
order zero to the E11 weighted representative; the result belongs to order s+1
of the exact signed graph/dual family and has the same multiplied amplitude. -/
theorem original_lowFrequency_signed_gain
    (d r : ℕ) (rCut : NativeE d → ℝ) (R B : ℝ)
    (hR : 0 ≤ R) (hB : 0 ≤ B) (hMeas : Measurable rCut)
    (hEven : ∀ ξ, rCut (-ξ) = rCut ξ)
    (hOutside : ∀ ξ, R < ‖ξ‖ → rCut ξ = 1)
    (hMagnitude : ∀ ξ, |1-rCut ξ| ≤ B)
    (s : ℤ) (u : Chart d r s) :
    ∃ v : Chart d r (s+1),
      ‖v‖ ≤ (inverseBound (s+1) * (B * Real.sqrt (1+R^2)) * forwardBound s) * ‖u‖ ∧
      field d r (s+1) v =ᵐ[volume] (fun ξ => (1-rCut ξ) • field d r s u ξ) := by
  obtain ⟨C,hC,hgain⟩ := WeightedLowFrequency.original_weighted_representative_gain
    d r rCut R B hR hB hMeas hEven hOutside hMagnitude
  obtain ⟨z,hz,_,hfield,_⟩ := hgain s (coordinates d r s u)
  let v : Chart d r (s+1) := (coordinates d r (s+1)).symm z
  have hv : coordinates d r (s+1) v = z := (coordinates d r (s+1)).apply_symm_apply z
  refine ⟨v,?_,?_⟩
  · have hb := (coordinate_bounds d r (s+1) v).2
    rw [hv] at hb
    calc
      ‖v‖ ≤ inverseBound (s+1) * ‖z‖ := hb
      _ ≤ inverseBound (s+1) * ((B * Real.sqrt (1+R^2)) * ‖coordinates d r s u‖) :=
        mul_le_mul_of_nonneg_left hz (inverseBound_nonneg _)
      _ ≤ inverseBound (s+1) * ((B * Real.sqrt (1+R^2)) * (forwardBound s * ‖u‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (coordinate_bounds d r s u).1
            (mul_nonneg hB (Real.sqrt_nonneg _))) (inverseBound_nonneg _)
      _ = _ := by ring
  · change (fun ξ => weight (-(s+1)) ξ • (coordinates d r (s+1) v).val ξ) =ᵐ[volume]
      (fun ξ => (1-rCut ξ) • (weight (-s) ξ • (coordinates d r s u).val ξ))
    rw [hv]
    exact hfield

/-- The negative-one endpoint produces actual unweighted order-zero data. -/
theorem negativeOne_to_zero_readback
    (d r : ℕ) (u : Chart d r (-1)) (v : Chart d r 0)
    (rCut : NativeE d → ℝ)
    (hv : field d r 0 v =ᵐ[volume] (fun ξ => (1-rCut ξ) • field d r (-1) u ξ)) :
    (fun ξ => realCoefficientFourier d r
      (completedWeakSlot d r 0 (zeroJetIndex d 0) v) ξ) =ᵐ[volume]
        (fun ξ => (1-rCut ξ) • field d r (-1) u ξ) :=
  (nonnegative_field_original d r 0 v).symm.trans hv

end P038.SignedFourier
