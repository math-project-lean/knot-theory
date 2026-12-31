import KnotHolonomy.Dots.Development.FixedConeBridge.ContractiveFixedAdjoint
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeWholeDeckAverageL2
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeL2Descent

/-! The actual native inverse descent ignores the non-equivariant component.
All operators and measures are the original whole-source and native L2 ones.
The deck average's proven contraction and literal fixed-cover formula suffice;
there is no postulated projection or inverse identification. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SingularAnalysis SingularAnalysis.FixedCone SU2OneForm
open SphereIntegration ReferenceConnection
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

/-- The adjoint finite average fixes every literal lifted native L2 vector. -/
theorem nativeWholeDeckAverageL2_adjoint_wholeCover
    (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) {R : ℝ} (hR : R ≤ innerRadius K)
    (u : H K (n : ℝ)) :
    ContinuousLinearMap.adjoint (nativeWholeDeckAverageL2 K hn ell hR)
      (wholeRegularCoverL2Map K hn ell z₀ b hR u) =
      wholeRegularCoverL2Map K hn ell z₀ b hR u :=
  adjoint_fixed_of_contractive (nativeWholeDeckAverageL2 K hn ell hR)
    (nativeWholeDeckAverageL2_norm_le K hn ell hR) _
    (nativeWholeDeckAverageL2_wholeCover K hn ell z₀ b hR u)

/-- Averaging a whole-source graph coordinate does not change its actual
native descent. This applies to arbitrary L2 data, without smoothness or
equivariance assumptions on the supplied vector. -/
theorem nativeWholeSourceDescent_average
    (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) {R : ℝ} (hR : R ≤ innerRadius K)
    (F : WholeRegularSourceL2 K R) :
    nativeWholeSourceDescent K hn ell z₀ b hR
      (nativeWholeDeckAverageL2 K hn ell hR F) =
      nativeWholeSourceDescent K hn ell z₀ b hR F := by
  apply ext_inner_left ℝ
  intro u
  rw [nativeWholeSourceDescent_apply, nativeWholeSourceDescent_apply,
    real_inner_smul_right, real_inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.adjoint_inner_left,
    nativeWholeDeckAverageL2_adjoint_wholeCover]

end KnotHolonomy.Dots.Development.FixedConeBridge
