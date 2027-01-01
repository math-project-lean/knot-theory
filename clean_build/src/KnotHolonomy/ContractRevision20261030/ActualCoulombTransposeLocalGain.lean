import KnotHolonomy.ContractRevision20261029.ActualOffAxisCoulombLocalGain

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The exact transposed four-row principal symbol is the already proved
Coulomb symbol with the Fourier sign reversed.  This is an algebraic
description of the transpose, not a change of the original physical
orientation, metric, weight or scalar/self-dual target.

The same existing local theorem, including full-axis removal, therefore
gives H1 for a locally L2 transpose-flux solution.  The actual lower-L2
adjoint caller must still derive this SAME flux from annihilation of the
genuine zero-jet target, with its measure, coefficient and log-weight
lower terms.  This file does not identify that adjoint or assert its
global domain, tail estimate, compactness, or finite-dimensional kernel.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function MeasureTheory
open scoped Topology ContDiff BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261030.ActualCoulombTransposeLocalGain
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261029.ActualCoulombCoordinateSymbol
open KnotHolonomy.ContractRevision20261029.ActualOffAxisCoulombLocalGain
open KnotHolonomy.Dots.Development.SingularAnalysis

theorem actualCoulombRealCoefficient_transpose
    (sigma : ℝ) (r j k : Fin 4) :
    actualCoulombRealCoefficient sigma j r k =
      actualCoulombRealCoefficient (-sigma) r j k := by
  fin_cases k <;> fin_cases r <;> fin_cases j <;>
    simp [actualCoulombRealCoefficient]

theorem actualCoulombCoordinateCoefficient_transpose
    (A : CoulombASD.Base ≃L[ℝ] CoulombASD.Base) (sigma : ℝ)
    (r j d : Fin 4) :
    actualCoulombCoordinateCoefficient A sigma j r d =
      actualCoulombCoordinateCoefficient A (-sigma) r j d := by
  unfold actualCoulombCoordinateCoefficient
  apply Finset.sum_congr rfl
  intro k _
  rw [actualCoulombRealCoefficient_transpose]

/-- No new Fourier or negative-Sobolev theory: apply the existing weak
local gain to the literal transposed coefficients.  Only the off-axis
test identity is requested, exactly as in the existing full-axis theorem.
All lower-order physical terms belong in the SAME L2 source g. -/
theorem actualOffAxisCoulomb_transpose_local_gain_one
    (A : CoulombASD.Base ≃L[ℝ] CoulombASD.Base) (sigma : ℝ)
    (hsigma : sigma = 1 ∨ sigma = -1)
    (U : Set (Model 4)) (hU : IsOpen U)
    (a : Fin 4 → Fin 4 → Fin 4 → Model 4 → ℝ)
    (ha : ∀ r j d, ContDiffOn ℝ ∞ (a r j d) U)
    (x0 : Model 4) (hx0 : x0 ∈ U)
    (hmatch : ∀ r j d, a r j d x0 = actualCoulombCoordinateCoefficient A sigma r j d) :
    ∃ Q : Set (Model 4), IsOpen Q ∧ x0 ∈ Q ∧ Q ⊆ U ∧
      ∀ (f g : Fin 4 → Model 4 → ℝ),
        (∀ j, LocallyL2 U (f j)) → (∀ r, LocallyL2 U (g r)) →
        (∀ (r : Fin 4) (test : Model 4 → ℝ),
          ContDiff ℝ ∞ test → HasCompactSupport test →
          tsupport test ⊆ U ∩ {z | ASDGeometry.normalProjection z ≠ 0} →
          (∫ z, g r z*test z) = -(∑ p : Fin 4 × Fin 4,
            ∫ z, actualCoulombLocalFlux (fun r j d => a j r d) f r p z *
              fderiv ℝ test z (actualCoulombFluxDirections p))) →
        ∀ j, nativeLocalFourierSobolev Q (f j) 1 := by
  have hnegative : -sigma = 1 ∨ -sigma = -1 := by
    rcases hsigma with rfl | rfl <;> norm_num
  apply actualOffAxisCoulomb_local_gain_one A (-sigma) hnegative U hU
    (fun r j d => a j r d) (fun r j d => ha j r d) x0 hx0
  intro r j d
  rw [hmatch, actualCoulombCoordinateCoefficient_transpose]

#print axioms actualCoulombRealCoefficient_transpose
#print axioms actualCoulombCoordinateCoefficient_transpose
#print axioms actualOffAxisCoulomb_transpose_local_gain_one
end KnotHolonomy.ContractRevision20261030.ActualCoulombTransposeLocalGain
end
