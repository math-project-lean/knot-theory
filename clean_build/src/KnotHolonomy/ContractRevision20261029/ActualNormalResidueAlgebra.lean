import KnotHolonomy.FullContracts20261013.ASDCharacteristicNumbers
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Module

/-!
The literal physical residue i(2P-Id) of the original normal reduction.
Its square, trace, and skew-Hermitian identity follow from the actual projection
and rank-one data on the same rank-two bundle. No diagonalizing frame, global
splitting, chosen curvature, or energy formula is supplied as a hypothesis.
These identities fix the physical normal-model coefficient needed before the
remaining differential and noncompact transgression arguments.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold
open scoped Manifold ContDiff ComplexConjugate
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013

namespace KnotHolonomy.ContractRevision20261029.ActualNormalResidueAlgebra
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : ASDSectors.FramedSU2Bundle.{u} d G) (R : ASDReference.NormalReduction E)

local instance actualAmbientFinite (q : Completion.Ambient d) :
    FiniteDimensional ℂ (E.AmbientFiber q) :=
  FiniteDimensional.of_injective
    (ASDCharacteristicNumbers.ambientFiberCoordinates E q).toLinearMap
    (ASDCharacteristicNumbers.ambientFiberCoordinates E q).injective

/-- The original fiber has complex dimension two by its actual bundle chart. -/
theorem actualAmbient_finrank (q : Completion.Ambient d) :
    Module.finrank ℂ (E.AmbientFiber q) = 2 := by
  rw [(ASDCharacteristicNumbers.ambientFiberCoordinates E q).toLinearEquiv.finrank_eq]
  simp [ASDSectors.SU2Model]

/-- The native continuous complex-linear map underlying the existing residue. -/
def residueEnd (q : R.neighborhood) : E.AmbientFiber q.val →L[ℂ] E.AmbientFiber q.val :=
  Complex.I • ((2 : ℂ) • R.projection q - ContinuousLinearMap.id ℂ _)

theorem residueEnd_apply (q : R.neighborhood) (v : E.AmbientFiber q.val) :
    residueEnd E R q v = ASDReference.residueAction E R q v := rfl

/-- Idempotence alone gives the exact native generator square, with sign -1. -/
theorem residueAction_square (q : R.neighborhood) (v : E.AmbientFiber q.val) :
    ASDReference.residueAction E R q (ASDReference.residueAction E R q v) = -v := by
  simp only [ASDReference.residueAction, map_smul, map_sub, R.idempotent,
    smul_sub, smul_smul]
  match_scalars <;> ring_nf <;> simp

theorem residueEnd_comp_self (q : R.neighborhood) :
    (residueEnd E R q).comp (residueEnd E R q) = -ContinuousLinearMap.id ℂ _ := by
  ext v
  exact residueAction_square E R q v

/-- The original rank-one projection has trace one on the actual fiber. -/
theorem projection_trace (q : R.neighborhood) :
    LinearMap.trace ℂ (E.AmbientFiber q.val) (R.projection q).toLinearMap = 1 := by
  have hp : IsIdempotentElem (R.projection q).toLinearMap := by
    ext v
    exact R.idempotent q v
  have hproj := LinearMap.IsIdempotentElem.isProj_range (R.projection q).toLinearMap hp
  simpa only [R.rank_one q, Nat.cast_one] using LinearMap.IsProj.trace hproj

/-- The existing physical residue is traceless; no matrix replacement is used. -/
theorem residueEnd_trace (q : R.neighborhood) :
    LinearMap.trace ℂ (E.AmbientFiber q.val) (residueEnd E R q).toLinearMap = 0 := by
  change LinearMap.trace ℂ (E.AmbientFiber q.val)
    (Complex.I • ((2 : ℂ) • (R.projection q).toLinearMap - LinearMap.id)) = 0
  simp [projection_trace E R q, LinearMap.trace_id, actualAmbient_finrank E q.val]

/-- Hermitian projection compatibility yields the exact skew-Hermitian action. -/
theorem residueAction_skew (q : R.neighborhood) (v w : E.AmbientFiber q.val) :
    inner ℂ (ASDReference.residueAction E R q v) w =
      -inner ℂ v (ASDReference.residueAction E R q w) := by
  simp only [ASDReference.residueAction, inner_smul_left, inner_smul_right,
    inner_sub_left, inner_sub_right, map_ofNat, Complex.conj_I, R.hermitian]
  ring

/-- The precise intrinsic trace normalization of the singular normal model. -/
theorem residueEnd_square_trace (q : R.neighborhood) :
    LinearMap.trace ℂ (E.AmbientFiber q.val)
      ((residueEnd E R q).comp (residueEnd E R q)).toLinearMap = -2 := by
  rw [residueEnd_comp_self]
  change LinearMap.trace ℂ (E.AmbientFiber q.val) (-LinearMap.id) = -2
  simp [LinearMap.trace_id, actualAmbient_finrank E q.val]

/-- The mixed trace pairs the actual normal residue with the native projected
line part, retaining the physical factor two and the imaginary-unit sign. -/
theorem trace_comp_residue (q : R.neighborhood)
    (T : E.AmbientFiber q.val →ₗ[ℂ] E.AmbientFiber q.val) :
    LinearMap.trace ℂ (E.AmbientFiber q.val) (T.comp (residueEnd E R q).toLinearMap) =
      Complex.I * (2 * LinearMap.trace ℂ (E.AmbientFiber q.val)
        (T.comp (R.projection q).toLinearMap) - LinearMap.trace ℂ (E.AmbientFiber q.val) T) := by
  change LinearMap.trace ℂ (E.AmbientFiber q.val)
    (T.comp (Complex.I • ((2 : ℂ) • (R.projection q).toLinearMap - LinearMap.id))) = _
  simp [LinearMap.comp_smul, LinearMap.comp_sub, smul_eq_mul]

/-- For a traceless physical curvature slot the mixed real trace is minus
TWICE the imaginary projected-line trace, in the original residue convention. -/
theorem real_trace_comp_residue (q : R.neighborhood)
    (T : E.AmbientFiber q.val →ₗ[ℂ] E.AmbientFiber q.val)
    (hT : LinearMap.trace ℂ (E.AmbientFiber q.val) T = 0) :
    (LinearMap.trace ℂ (E.AmbientFiber q.val)
      (T.comp (residueEnd E R q).toLinearMap)).re =
      -2 * (LinearMap.trace ℂ (E.AmbientFiber q.val)
        (T.comp (R.projection q).toLinearMap)).im := by
  rw [trace_comp_residue, hT]
  simp

/-- The normal-normal trace coefficient for the SAME actual residue, with
arbitrary real two-form slot coefficients. This fixes the quadratic sign. -/
theorem real_trace_scaled_residues (q : R.neighborhood) (a b : ℝ) :
    (LinearMap.trace ℂ (E.AmbientFiber q.val)
      (((a : ℂ) • (residueEnd E R q).toLinearMap).comp
        ((b : ℂ) • (residueEnd E R q).toLinearMap))).re = -2 * a * b := by
  have hs := residueEnd_square_trace E R q
  change LinearMap.trace ℂ (E.AmbientFiber q.val)
    ((residueEnd E R q).toLinearMap.comp (residueEnd E R q).toLinearMap) = -2 at hs
  simp only [LinearMap.smul_comp, LinearMap.comp_smul, map_smul, smul_eq_mul]
  rw [hs]
  simp
  ring

#print axioms residueAction_square
#print axioms residueEnd_trace
#print axioms residueAction_skew
#print axioms residueEnd_square_trace
#print axioms real_trace_comp_residue
#print axioms real_trace_scaled_residues

end KnotHolonomy.ContractRevision20261029.ActualNormalResidueAlgebra
end
