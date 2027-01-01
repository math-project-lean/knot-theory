import P046FiniteSymbol

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open MeasureTheory Filter Set FourierTransform
open scoped ENNReal Topology InnerProductSpace
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeFiniteFourier

namespace P046.SymbolOperator

theorem bracket_neg_nat_le_one {d : ℕ} (η : NativeE d) (n : ℕ) :
    FourierWeights.bracket η ^ (-(n : ℤ)) ≤ 1 := by
  rw [zpow_neg, zpow_natCast]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (FourierWeights.one_le_bracket η))

theorem FiniteSymbol.value_bound {d r t : ℕ} {s : ℤ}
    (a : FiniteSymbol d r t s) (x η : NativeE d) : ‖a.value x η‖ ≤ a.bound := by
  by_cases hx : x ∈ a.carrier
  · have hj := a.jets η 0 (Nat.zero_le _) x hx
    simp only [norm_iteratedFDeriv_zero] at hj
    have he : FourierWeights.bracket η ^ (-1 : ℤ) ≤ 1 := bracket_neg_nat_le_one η 1
    exact hj.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left he a.nonneg)
  · have hz : a.value x η = 0 := image_eq_zero_of_notMem_tsupport (f := fun y => a.value y η)
      (fun hm => hx (a.support η hm))
    simpa only [hz, norm_zero] using a.nonneg

theorem FiniteSymbol.spatialKernel_bound {d r t : ℕ} {s : ℤ}
    (a : FiniteSymbol d r t s) (ξ η : NativeE d) :
    ‖spatialKernel a.value ξ η‖ ≤ a.fourierBound := by
  have hx := bracket_neg_nat_le_one (ξ-η) (2*FourierWeights.jetHalfOrder d s)
  have hy : FourierWeights.bracket η ^ (-1 : ℤ) ≤ 1 := bracket_neg_nat_le_one η 1
  have h0 := (zpow_pos (FourierWeights.bracket_pos (ξ-η))
    (-(2*FourierWeights.jetHalfOrder d s : ℕ) : ℤ)).le
  calc
    _ ≤ a.fourierBound *
      FourierWeights.bracket (ξ-η) ^ (-(2*FourierWeights.jetHalfOrder d s : ℕ) : ℤ) *
        FourierWeights.bracket η ^ (-1 : ℤ) := a.fourier_decay ξ η
    _ ≤ a.fourierBound * 1 * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hx a.fourierBound_nonneg) hy
        (zpow_pos (FourierWeights.bracket_pos η) _).le
        (by simpa only [mul_one] using a.fourierBound_nonneg)
    _ = _ := by ring

theorem FiniteSymbol.spatialKernel_continuous {d r t : ℕ} {s : ℤ}
    (a : FiniteSymbol d r t s) :
    Continuous (fun p : NativeE d × NativeE d => spatialKernel a.value p.1 p.2) :=
  FourierKernel.continuous_fourierKernel a.value a.continuous a.carrier a.compact a.support

end P046.SymbolOperator
