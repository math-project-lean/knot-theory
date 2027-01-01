import P046SignedTests

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1200000
open scoped Topology InnerProductSpace
open P038.SignedFourier
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteFourier P038.FourierWeightedReal

namespace P046.Composition

local instance (d r : ℕ) : InnerProductSpace ℝ (Spectrum d r) :=
  InnerProductSpace.complexToReal
local instance (d r : ℕ) : InnerProductSpace ℝ (realSpectrum d r) :=
  @Submodule.innerProductSpace ℝ (Spectrum d r) _ _ _ (realSpectrum d r)

/-- Evaluation against a fixed original real Schwartz test is continuous on
every unchanged signed chart space. -/
def distributionEvaluation (d r : ℕ) (s : ℤ) (f : P046.SignedTests.Test d r) :
    Chart d r s →L[ℝ] ℝ :=
  (innerSL ℝ (P046.SignedTests.testCoordinates d r (-s) f)).comp
    (coordinates d r s).toContinuousLinearMap

theorem distributionEvaluation_apply (d r : ℕ) (s : ℤ)
    (f : P046.SignedTests.Test d r) (u : Chart d r s) :
    distributionEvaluation d r s f u = P046.SignedTests.distribution d r s u f := by
  change inner ℝ (P046.SignedTests.testCoordinates d r (-s) f)
    (coordinates d r s u) = inner ℝ (coordinates d r s u)
      (P046.SignedTests.testCoordinates d r (-s) f)
  exact real_inner_comm _ _

/-- Extend the proved differential composition on original Schwartz inputs
by their density. L is the same actual formal transpose on tests. The weak
output is read on every test, and no compact-support condition is imposed on
the completed input or on the transpose output. -/
theorem weak_composition_extension (d r r' t : ℕ) (s : ℤ)
    (Q : Chart d r s →L[ℝ] Chart d r' (s+1))
    (M : Chart d r s →L[ℝ] Chart d t s)
    (R : Chart d r s →L[ℝ] Chart d t (s+1))
    (L : P046.SignedTests.Test d t →ₗ[ℝ] P046.SignedTests.Test d r')
    (hTest : ∀ (f : P046.SignedTests.Test d r) (g : P046.SignedTests.Test d t),
      P046.SignedTests.distribution d r' (s+1) (Q (P046.SignedTests.insertion d r s f)) (L g) =
        P046.SignedTests.distribution d t s (M (P046.SignedTests.insertion d r s f)) g +
        P046.SignedTests.distribution d t (s+1) (R (P046.SignedTests.insertion d r s f)) g)
    (u : Chart d r s) (g : P046.SignedTests.Test d t) :
    P046.SignedTests.distribution d r' (s+1) (Q u) (L g) =
      P046.SignedTests.distribution d t s (M u) g +
      P046.SignedTests.distribution d t (s+1) (R u) g := by
  let left := (distributionEvaluation d r' (s+1) (L g)).comp Q
  let right := (distributionEvaluation d t s g).comp M +
    (distributionEvaluation d t (s+1) g).comp R
  have he : (fun v => left v) = fun v => right v :=
    (P046.SignedTests.insertion_dense d r s).equalizer left.continuous right.continuous
      (funext fun f => by
        change distributionEvaluation d r' (s+1) (L g) (Q (P046.SignedTests.insertion d r s f)) =
          distributionEvaluation d t s g (M (P046.SignedTests.insertion d r s f)) +
          distributionEvaluation d t (s+1) g (R (P046.SignedTests.insertion d r s f))
        simp only [distributionEvaluation_apply]
        exact hTest f g)
  have h := congrFun he u
  change distributionEvaluation d r' (s+1) (L g) (Q u) =
    distributionEvaluation d t s g (M u) + distributionEvaluation d t (s+1) g (R u) at h
  simpa only [distributionEvaluation_apply] using h

end P046.Composition
