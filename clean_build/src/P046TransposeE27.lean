import P046SignedTests
import P046Transpose

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1200000
open scoped Topology InnerProductSpace
open P038.SignedFourier P046.Transpose
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteFourier P038.FourierWeightedReal

namespace P046.E27Input

local instance (d r : ℕ) : InnerProductSpace ℝ (Spectrum d r) :=
  InnerProductSpace.complexToReal
local instance (d r : ℕ) : InnerProductSpace ℝ (realSpectrum d r) :=
  @Submodule.innerProductSpace ℝ (Spectrum d r) _ _ _ (realSpectrum d r)

theorem transpose_original_distribution (d r r' : ℕ) (s : ℤ)
    (T : Chart d r (-s-1) →L[ℝ] Chart d r' (-s))
    (u : Chart d r' s) (f : SignedTests.Test d r) :
    SignedTests.distribution d r (s+1) (transpose d r r' s T u) f =
      realPair d r' s (-s) u (T (SignedTests.insertion d r (-s-1) f)) := by
  rw [SignedTests.distribution_apply, real_inner_comm]
  have hi : -(s+1) = -s-1 := by omega
  rw [hi]
  have h := transpose_test_duality d r r' s T u (SignedTests.insertion d r (-s-1) f)
  simpa only [realPair, SignedTests.insertion_coordinates] using h

/-- The actual regularizing term required at the E27 input boundary.
Both maps are taken at -s-1 before transposing, and their output fibre is
reversed. The external E25/E26/E27 proof is not assumed here. -/
def regularizingTerm (d r r' : ℕ) (s : ℤ)
    (Q : Chart d r (-s-1) →L[ℝ] Chart d r' (-s))
    (R : Chart d r (-s-1) →L[ℝ] Chart d r (-s))
    (f : Chart d r' s) (w : Chart d r s) : Chart d r (s+1) :=
  transpose d r r' s Q f - transpose d r r s R w

theorem regularizingTerm_real_test (d r r' : ℕ) (s : ℤ)
    (Q : Chart d r (-s-1) →L[ℝ] Chart d r' (-s))
    (R : Chart d r (-s-1) →L[ℝ] Chart d r (-s))
    (f : Chart d r' s) (w : Chart d r s) (g : SignedTests.Test d r) :
    SignedTests.distribution d r (s+1) (regularizingTerm d r r' s Q R f w) g =
      realPair d r' s (-s) f (Q (SignedTests.insertion d r (-s-1) g)) -
      realPair d r s (-s) w (R (SignedTests.insertion d r (-s-1) g)) := by
  have hsub (a b : Chart d r (s+1)) :
      SignedTests.distribution d r (s+1) (a-b) g =
        SignedTests.distribution d r (s+1) a g - SignedTests.distribution d r (s+1) b g := by
    simp only [SignedTests.distribution_apply, map_sub, inner_sub_left]
  rw [regularizingTerm, hsub,
    transpose_original_distribution d r r' s Q f g,
    transpose_original_distribution d r r s R w g]

/-- Explicit finite graph-norm constants for the very term E27 consumes. -/
theorem regularizingTerm_bound (d r r' : ℕ) (s : ℤ)
    (Q : Chart d r (-s-1) →L[ℝ] Chart d r' (-s))
    (R : Chart d r (-s-1) →L[ℝ] Chart d r (-s))
    (f : Chart d r' s) (w : Chart d r s) :
    ‖regularizingTerm d r r' s Q R f w‖ ≤
      (inverseBound (s+1) * forwardBound (-s) * ‖Q‖ *
        inverseBound (-s-1) * forwardBound s) * ‖f‖ +
      (inverseBound (s+1) * forwardBound (-s) * ‖R‖ *
        inverseBound (-s-1) * forwardBound s) * ‖w‖ := by
  exact (norm_sub_le _ _).trans (add_le_add
    (transpose_norm_bound d r r' s Q f) (transpose_norm_bound d r r s R w))

theorem regularizingTerm_unique (d r r' : ℕ) (s : ℤ)
    (Q : Chart d r (-s-1) →L[ℝ] Chart d r' (-s))
    (R : Chart d r (-s-1) →L[ℝ] Chart d r (-s))
    (f : Chart d r' s) (w : Chart d r s) (v : Chart d r (s+1))
    (hv : ∀ g : SignedTests.Test d r,
      SignedTests.distribution d r (s+1) v g =
        realPair d r' s (-s) f (Q (SignedTests.insertion d r (-s-1) g)) -
        realPair d r s (-s) w (R (SignedTests.insertion d r (-s-1) g))) :
    v = regularizingTerm d r r' s Q R f w := by
  apply SignedTests.distribution_injective d r (s+1)
  ext g
  exact (hv g).trans (regularizingTerm_real_test d r r' s Q R f w g).symm

end P046.E27Input
