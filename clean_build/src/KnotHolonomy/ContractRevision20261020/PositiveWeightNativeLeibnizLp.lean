import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeTensorCommutatorAllJets
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
Integrating the exact finite Leibniz derivative allocation. Every term uses
factor orders adding to the original order; no simultaneous extra derivative
of both factors or unproved product-output admission is introduced.
-/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Filter
open scoped Topology ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

variable {X : Type*} [MeasurableSpace X] (mu : Measure X)

theorem nativeLeibnizConvolution_memLp (j : ℕ) (A B : ℕ → X → ℝ) (s : ℝ≥0∞)
    (h : ∀ i k : ℕ, i+k=j → MemLp (fun x => A i x * B k x) s mu) :
    MemLp (fun x => nativeLeibnizConvolution j (fun i => A i x) (fun k => B k x)) s mu := by
  induction j generalizing A B with
  | zero => exact h 0 0 rfl
  | succ j ih =>
      have hleft := ih (fun i => A (i+1)) B (fun i k hik => h (i+1) k (by omega))
      have hright := ih A (fun k => B (k+1)) (fun i k hik => h i (k+1) (by omega))
      exact hleft.add hright

/-- A global L2 bound for the same finite derivative allocation, with a
coarse finite constant sufficient for the original bounded-operator gate. -/
theorem nativeLeibnizConvolution_eLpNorm_two_bound (j : ℕ) (A B : ℕ → X → ℝ)
    (c : ℝ≥0∞) (h : ∀ i k : ℕ, i+k=j → eLpNorm (fun x => A i x * B k x) 2 mu ≤ c) :
    eLpNorm (fun x => nativeLeibnizConvolution j (fun i => A i x) (fun k => B k x)) 2 mu ≤
      (2 : ℝ≥0∞)^j * c := by
  induction j generalizing A B with
  | zero => simpa only [nativeLeibnizConvolution,pow_zero,one_mul] using h 0 0 rfl
  | succ j ih =>
      have hleft := ih (fun i => A (i+1)) B (fun i k hik => h (i+1) k (by omega))
      have hright := ih A (fun k => B (k+1)) (fun i k hik => h i (k+1) (by omega))
      calc
        _ ≤ eLpNorm (fun x => nativeLeibnizConvolution j (fun i => A (i+1) x)
              (fun k => B k x)) 2 mu +
            eLpNorm (fun x => nativeLeibnizConvolution j (fun i => A i x)
              (fun k => B (k+1) x)) 2 mu := eLpNorm_add_le (by norm_num)
        _ ≤ (2 : ℝ≥0∞)^j*c + (2 : ℝ≥0∞)^j*c := add_le_add hleft hright
        _ = _ := by rw [pow_succ,mul_assoc,two_mul,mul_add]

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
