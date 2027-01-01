import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E05Commutation
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped ContDiff Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeMollifiers
open NativeCompactTestStages

/-- The order matches the transposed finite test derivative sequence. Each
intermediate derivative is an actual E01 stagewise finite-order distribution. -/
def repeatedDistributionDerivative (d r : ℕ) :
    List (NativeE d) → ChartDistribution d r → ChartDistribution d r
  | [], T => T
  | v :: vs, T => repeatedDistributionDerivative d r vs (distributionDerivative d r v T)

theorem repeated_distribution_convolution (d r : ℕ) (ε : ℝ) (hε : 0 < ε)
    (vs : List (NativeE d)) (T : ChartDistribution d r) (f : compactTests d r) :
    distributionConvolutionAction d r ε hε (repeatedDistributionDerivative d r vs T) f =
      (-1 : ℝ) ^ vs.length *
        distributionConvolutionAction d r ε hε T (repeatedDirectionalCompact d r vs f) := by
  induction vs generalizing T with
  | nil => simp [repeatedDistributionDerivative, repeatedDirectionalCompact]
  | cons v vs ih =>
    rw [repeatedDistributionDerivative, ih, distribution_derivative_convolution]
    simp only [List.length_cons, pow_succ, repeatedDirectionalCompact]
    ring

#print axioms repeated_distribution_convolution
end NativeMollifiers
end KnotHolonomy.ContractRevision20261117.SourceForward0306
