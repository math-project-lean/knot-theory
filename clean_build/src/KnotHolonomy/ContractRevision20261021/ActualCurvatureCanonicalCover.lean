import KnotHolonomy.ContractRevision20261021.ActualCurvatureNormalLift
import KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverLp

/-!
The canonical full-cover zero/first tensors in the new completion proof
are literally the SAME tensors used by the already fixed actual physical
curvature. These identities introduce no new tensor representative and
no new curvature witness. SOURCE CANDIDATE, not yet compiled or audited.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261021.ActualCurvatureCanonicalCover
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
open KnotHolonomy.ContractRevision20261021.ActualCurvatureNormalLift
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverLp
open KnotHolonomy.ContractRevision20261020.NativeCanonicalNormalTensor
open KnotHolonomy.ContractRevision20261020.NativeModelCurvaturePolynomial
open KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

theorem canonicalCoverTensor_zero_eq_background
    (s : Completion.Surface d)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S) :
    canonicalCoverTensor S hS s 1 (S.order - 1) u 0 =
      nativeNormalTensorPullback S s (canonicalBackground S hS u) := rfl

theorem canonicalCoverTensor_first_eq_derivative
    (s : Completion.Surface d)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S) :
    canonicalCoverTensor S hS s 1 (S.order - 1) u
        ⟨1, by have hm := hS.order_admissible; omega⟩ =
      nativeNormalTensorPullback S s (canonicalDerivative S hS u) := rfl

/-- A literal identity with the existing actual F's full-cover
polynomial, before using any weak or Fourier regularity result. -/
theorem actualCoverCurvature_eq_canonical_polynomial
    (s : Completion.Surface d)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    actualCoverCurvature S hS s u =
      nativeModelWeakCurvature
        (canonicalCoverTensor S hS s 1 (S.order - 1) u.val 0)
        (canonicalCoverTensor S hS s 1 (S.order - 1) u.val
          ⟨1, by have hm := hS.order_admissible; omega⟩)
        (recoveredCoverTensor (referenceCoverCoefficients S hS s)) := rfl

/-- The actual cyclic lower Bianchi expression of that SAME zero tensor,
SAME full curvature and SAME reference cover connection. -/
def actualCoverBianchiSource
    (s : Completion.Surface d)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (i j k : Fin 4)
    (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) :
    Model 4 → ℝ :=
  nativeModelCurvatureBianchiSource
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    (referenceCoverCoefficients S hS s)
    (canonicalCoverTensor S hS s 1 (S.order - 1) u.val 0)
    (actualCoverCurvature S hS s u) i j k out

#print axioms canonicalCoverTensor_zero_eq_background
#print axioms canonicalCoverTensor_first_eq_derivative
#print axioms actualCoverCurvature_eq_canonical_polynomial
#print axioms actualCoverBianchiSource
end KnotHolonomy.ContractRevision20261021.ActualCurvatureCanonicalCover
