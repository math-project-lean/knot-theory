import KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricRegularity
import KnotHolonomy.ContractRevision20261020.NativePositivePairingCompactBound

/-! Uniform lower bounds for the already identified actual covering
metric on a compact set that may meet the axis. The proof uses its full
smooth positive extension and the compact unit sphere. -/
noncomputable section
open Set Function
open scoped Topology ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricBounds
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open NativeNormalCoverMetricRegularity

/-- One positive constant controls every tangent throughout the same
compact full cover set, including every axis point in that set. -/
theorem actualCoverMetricTensor_compact_lower_bound (nu : ℕ)
    (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (ha : ContDiff ℝ ∞ a)
    (C : Set (Model 4)) (hC : IsCompact C) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ C, ∀ u : Model 4,
      c * ‖u‖ ^ 2 ≤ actualCoverMetricTensor nu b a z u u :=
  continuousPositivePairing_compact_lower_bound _
    (actualCoverMetricTensor_contDiff nu b a ha).continuous
    (actualCoverMetricTensor_positive nu b a) C hC

#print axioms actualCoverMetricTensor_compact_lower_bound

end KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricBounds
