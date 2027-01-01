import KnotHolonomy.ContractRevision20261125.P003.BoundaryL2
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I03

/-! I03 completion of the actual boundary L2 form constructed in BoundaryL2. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold MeasureTheory
open scoped Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryL2
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open BoundaryFullCore

abbrev completedL2 (K : Representative) {n : ℕ} (hn : 0 < (n : ℝ))
    (ell : ℕ) (circle0 : Circle) :=
  NativeSobolevCompletion.completedCore (zeroPreInner K hn ell circle0)

def completedInsertion (K : Representative) {n : ℕ} (hn : 0 < (n : ℝ))
    (ell : ℕ) (circle0 : Circle) : Core K n ell →ₗ[ℝ] completedL2 K hn ell circle0 :=
  NativeSobolevCompletion.coreInsertion (zeroPreInner K hn ell circle0)

theorem completedInsertion_norm_sq (K : Representative) {n : ℕ} (hn : 0 < (n : ℝ))
    (ell : ℕ) (circle0 : Circle) (u : Core K n ell) :
    ‖completedInsertion K hn ell circle0 u‖ ^ 2 =
      ∫ p, extendedInner K (n : ℝ) circle0 p (nativeField u p) (nativeField u p)
        ∂patchedConeMeasure K (n : ℝ) := by
  rw [completedInsertion, NativeSobolevCompletion.coreInsertion_norm_sq]
  exact valueMap_inner K hn ell circle0 u u

theorem completedInsertion_inner (K : Representative) {n : ℕ} (hn : 0 < (n : ℝ))
    (ell : ℕ) (circle0 : Circle) (u v : Core K n ell) :
    ⟪completedInsertion K hn ell circle0 u, completedInsertion K hn ell circle0 v⟫_ℝ =
      ⟪valueMap K hn ell circle0 u, valueMap K hn ell circle0 v⟫_ℝ :=
  NativeSobolevCompletion.coreInsertion_inner (zeroPreInner K hn ell circle0) u v

theorem completedInsertion_denseRange (K : Representative) {n : ℕ}
    (hn : 0 < (n : ℝ)) (ell : ℕ) (circle0 : Circle) :
    DenseRange (completedInsertion K hn ell circle0) :=
  NativeSobolevCompletion.coreInsertion_denseRange (zeroPreInner K hn ell circle0)

end KnotHolonomy.ContractRevision20261125.P003.BoundaryL2
