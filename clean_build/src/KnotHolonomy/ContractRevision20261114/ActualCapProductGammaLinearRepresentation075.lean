import KnotHolonomy.ContractRevision20261114.ActualCapProductSmoothSubmodule075

/-!
SOURCE-FIRST / UNBUILT. Child Lean/import/probe/compiler/guard0.

The actual inverse-base Gamma maps form a REAL linear representation on
actual023 SAME old smooth forms. Smoothness is actual022; inverse-pair and
group laws are actual018. Linearity is proved by literal coefficient and
tangent-slot evaluation, not supplied as a wanted premise. No new form
carrier or fullAdjoint complex Module is introduced. The public readback
retains EXACT old raw Rg=(sigma(g inverse))* and the original sigma(+1)=P.
Character labels/admissibility, lower-C subcomplex adapters and projectors
are separate. This representation is not identified with a curved native
connection or the original complementary physical bundle on the axis.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261114.ActualCapProductGammaLinearRepresentation075
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.FullContracts20261013.ASDAdjoint
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261114.ActualCapInteriorProductForms075
open KnotHolonomy.ContractRevision20261114.ActualCapProductGammaRawPullback075
open KnotHolonomy.ContractRevision20261114.ActualCapProductGammaSmoothD075
open KnotHolonomy.ContractRevision20261114.ActualCapProductSmoothSubmodule075

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

private def actualGammaLinearEquiv (k : ℕ) (g : Multiplicative (ZMod n)) :
    letI := capInteriorEuclideanChartedSpace x d n hn
    (capProductSmoothSubmodule x d n hn k) ≃ₗ[ℝ]
      (capProductSmoothSubmodule x d n hn k) := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  exact
    { toFun := fun A => capProductGammaSmoothPullback x d n hn k g A
      invFun := fun A => capProductGammaSmoothPullback x d n hn k (g⁻¹) A
      left_inv := by
        intro A
        apply Subtype.ext
        exact (capProductGammaRawPullback_inverse x d n hn k g A.val).2
      right_inv := by
        intro A
        apply Subtype.ext
        exact (capProductGammaRawPullback_inverse x d n hn k g A.val).1
      map_add' := by
        intro A B
        apply Subtype.ext
        funext p
        apply ContinuousAlternatingMap.ext
        intro v
        rfl
      map_smul' := by
        intro r A
        apply Subtype.ext
        funext p
        apply ContinuousAlternatingMap.ext
        intro v
        rfl }

/-- Genuine covariant Gamma representation by REAL linear equivalences
on exactly the old smooth forms, not a fullAdjoint character declaration. -/
def capProductGammaLinearRepresentation (k : ℕ) :
    letI := capInteriorEuclideanChartedSpace x d n hn
    Multiplicative (ZMod n) →*
      ((capProductSmoothSubmodule x d n hn k) ≃ₗ[ℝ]
        (capProductSmoothSubmodule x d n hn k)) := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  exact
    { toFun := actualGammaLinearEquiv x d n hn k
      map_one' := by
        apply LinearEquiv.ext
        intro A
        apply Subtype.ext
        change capProductGammaRawPullback x d n hn k 1 A.val = A.val
        exact (capProductGammaRawPullback_laws x d n hn k).1 A.val
      map_mul' := by
        intro g h
        apply LinearEquiv.ext
        intro A
        apply Subtype.ext
        change capProductGammaRawPullback x d n hn k (g * h) A.val =
          capProductGammaRawPullback x d n hn k g
            (capProductGammaRawPullback x d n hn k h A.val)
        exact (capProductGammaRawPullback_laws x d n hn k).2 g h A.val }

/-- Exact old raw inverse-base action readback. No sign or character label
has been inserted by the real-linear representation construction. -/
theorem capProductGammaLinearRepresentation_apply (k : ℕ)
    (g : Multiplicative (ZMod n)) (A : CapProductSmoothForm x d n hn k) :
    letI := capInteriorEuclideanChartedSpace x d n hn
    ((capProductGammaLinearRepresentation x d n hn k) g A).val =
      capProductGammaRawPullback x d n hn k g A.val := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  rfl

end KnotHolonomy.ContractRevision20261114.ActualCapProductGammaLinearRepresentation075
