import KnotHolonomy.ContractRevision20261114.LowerRootNative057
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
SOURCE-FIRST / UNBUILT. Child Lean/import/probe/compiler/guard0.

Reuse the EXACT pure actual70956 lower-isometry proof/function, with its ORIGINAL
trace-Hilbert norm and lower A10 sign, in every coefficient value of a
real tangent alternating form. This is a genuine real linear isometry
of CAMs, not a new complex scalar action on the rank3 AdjointModel.
On its image, multiplication by i is EXACT signedRootJ=-ad(H)/2.

A fixed bounded postmap has genuine C-infinity and a derivative given
by the actual Frechet chain rule. The UNSCALED alternating finite sum
then commutes with it by additivity and integer scalar preservation.
No wanted D/postmap equality is an input. UniqueDiffOn and C-infinity
are properties of a test chart domain/form; actual cap charts supply
UniqueDiffOn via their genuine open targets. No new SOURCE premise.
This proves coefficient calculus, not a compact primitive/PD theorem.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261114.ActualLowerCoefficientExterior027
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.ContractRevision20261020
open NativeAdjointModelIdentification
open KnotHolonomy.ContractRevision20261114.LowerRootNative057

-- Exact pure lower-isometry proof body from actual70956, given a private
-- NEWOWN name so no unnecessary gauge/cap-reference import is needed.
-- Its toFun is definitionally the SAME original lowerNative, and its
-- norm/scalar/adjoint-J suppliers are exactly the original qualified057.
private def lowerRootRealIsometry : ℂ →ₗᵢ[ℝ] AdjointModel where
  toFun := lowerNative
  map_add' z w := by
    apply nativeHilbertEquiv.injective
    rw [map_add, nativeHilbert_lowerNative, nativeHilbert_lowerNative,
      nativeHilbert_lowerNative]
    change WithLp.toLp 2 ((0 : ℝ), -star (z + w)) =
      WithLp.toLp 2 ((0 : ℝ), -star z) + WithLp.toLp 2 ((0 : ℝ), -star w)
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℂ).injective
    ext <;> simp [add_comm]
  map_smul' r z := by
    change lowerNative (r • z) = r • lowerNative z
    simpa only [Complex.real_smul] using lowerNative_real_smul r z
  norm_map' := norm_lowerNative


universe uX uV uW

-- The fixed-chain calculus is proved on OPAQUE normed coefficient spaces
-- before substituting CAMs, keeping the intermediate dictionaries exact.
private theorem fixedPostmap_hasFDerivWithinAt
    {X : Type uX} {V : Type uV} {W : Type uW}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (P : V →L[ℝ] W) (A : X → V) (U : Set X) (x : X)
    (hA : DifferentiableWithinAt ℝ A U x) :
    HasFDerivWithinAt (fun y => P (A y)) (P.comp (fderivWithin ℝ A U x)) U x := by
  have hPder : HasFDerivAt (fun B : V => P B) P (A x) :=
    (P.hasStrictFDerivAt (x := A x)).hasFDerivAt
  exact HasFDerivAt.comp_hasFDerivWithinAt (𝕜 := ℝ) (E := X) (F := V) (G := W)
    x hPder hA.hasFDerivWithinAt

universe uE
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The EXACT actual lower embedding applied to every coefficient value;
the same operator norm is preserved, with no factor2 or renormalization. -/
def lowerCoefficientCAM (k : ℕ) :
    (E [⋀^Fin k]→L[ℝ] ℂ) →ₗᵢ[ℝ] (E [⋀^Fin k]→L[ℝ] AdjointModel) where
  toFun A := lowerRootRealIsometry.toContinuousLinearMap.compContinuousAlternatingMap A
  map_add' A B := by
    apply ContinuousAlternatingMap.ext
    intro v
    change lowerRootRealIsometry (A v + B v) =
      lowerRootRealIsometry (A v) + lowerRootRealIsometry (B v)
    exact lowerRootRealIsometry.map_add _ _
  map_smul' r A := by
    apply ContinuousAlternatingMap.ext
    intro v
    change lowerRootRealIsometry (r • A v) = r • lowerRootRealIsometry (A v)
    exact lowerRootRealIsometry.map_smul r _
  norm_map' A := lowerRootRealIsometry.norm_compContinuousAlternatingMap A

-- Complex structure is transported ONLY on this lower image; this is
-- the original signed lower J, not an ambient Adjoint complex Module.
private theorem lowerCoefficientCAM_signedJ (k : ℕ)
    (A : E [⋀^Fin k]→L[ℝ] ℂ) (v : Fin k → E) :
    signedRootJ (lowerCoefficientCAM k A v) = lowerCoefficientCAM k (Complex.I • A) v := by
  change signedRootJ (lowerNative (A v)) = lowerNative (Complex.I * A v)
  exact signedRootJ_lowerNative (A v)

/-- Genuine smoothness and exterior-D coefficient naturality for the
EXACT fixed lower embedding. Actual cap targets produce hU; hA is the
genuine smooth test-form criterion, not a new original Source premise. -/
theorem lowerCoefficientCAM_smooth_exterior (k : ℕ)
    (A : E → E [⋀^Fin k]→L[ℝ] ℂ) (U : Set E)
    (hU : UniqueDiffOn ℝ U) (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (fun y => lowerCoefficientCAM k (A y)) U ∧
      ∀ x ∈ U, extDerivWithin (fun y => lowerCoefficientCAM k (A y)) U x =
        lowerCoefficientCAM (k + 1) (extDerivWithin A U x) := by
  let P : (E [⋀^Fin k]→L[ℝ] ℂ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] AdjointModel) :=
    (lowerCoefficientCAM k).toContinuousLinearMap
  let L : ℂ →L[ℝ] AdjointModel := lowerRootRealIsometry.toContinuousLinearMap
  have hP : ContDiff ℝ ∞ P :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E [⋀^Fin k]→L[ℝ] ℂ)
      (F := E [⋀^Fin k]→L[ℝ] AdjointModel) (n := ∞) P
  constructor
  · exact hP.comp_contDiffOn hA
  · intro x hx
    have hdA : DifferentiableWithinAt ℝ A U x :=
      (hA x hx).differentiableWithinAt (by simp)
    have hchain : HasFDerivWithinAt (fun y => P (A y))
        (P.comp (fderivWithin ℝ A U x)) U x :=
      fixedPostmap_hasFDerivWithinAt (X := E)
        (V := E [⋀^Fin k]→L[ℝ] ℂ) (W := E [⋀^Fin k]→L[ℝ] AdjointModel)
        (P := P) (A := A) (U := U) (x := x) (hA := hdA)
    have hdf : fderivWithin ℝ (fun y => P (A y)) U x = P.comp (fderivWithin ℝ A U x) :=
      hchain.fderivWithin (hU x hx)
    apply ContinuousAlternatingMap.ext
    intro v
    change ContinuousAlternatingMap.alternatizeUncurryFin
        (fderivWithin ℝ (fun y => P (A y)) U x) v =
      L (ContinuousAlternatingMap.alternatizeUncurryFin (fderivWithin ℝ A U x) v)
    rw [hdf,ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    change (∑ i : Fin (k + 1), ((-1 : ℤ) ^ i.val) •
        L ((fderivWithin ℝ A U x) (v i) (i.removeNth v))) =
      L (∑ i : Fin (k + 1), ((-1 : ℤ) ^ i.val) •
        (fderivWithin ℝ A U x) (v i) (i.removeNth v))
    simp only [map_sum,map_zsmul]

end KnotHolonomy.ContractRevision20261114.ActualLowerCoefficientExterior027
