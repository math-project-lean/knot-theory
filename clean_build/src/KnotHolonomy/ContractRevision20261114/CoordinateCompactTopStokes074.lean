import KnotHolonomy.Dots.Development.ChernSimonsFunctional.CompactStokes
import KnotHolonomy.Dots.SharedGeometry

/-!
SOURCE-FIRST / NEW UNBUILT. Auxiliary coordinate 3-coefficient Stokes.
E4 is the literal original SharedGeometry.E4, whose ordered coordinates
are EuclideanSpace R (Fin4); values are the actual normed real space C.
For beta_i, omit slot i of (e0,e1,e2,e3), hence the sign (-1)^i.

This file defines ONLY the coordinate top coefficient and proves actual
Haar integrability and zero integral of its signed derivative sum. It
uses existing genuine compact directional derivative Stokes, not an input
integral-zero/trace statement. The smoothness/compact support hypotheses
are on the variable coordinate coefficients, not new SOURCE premises.

No selected primary supplies an actual all-degree cap 3/4-form carrier
or its exterior-D coordinate evaluation, so this is explicitly an
AUXILIARY coordinate model, NOT yet a theorem about that native carrier.
Chart/frame extension of actual compact forms, positive physical density,
physical1/n, trace-one normalization, singular integration/deck/relative
MV/PD and global pairing are separate OPEN bridges. No identification
Haar=physical measure, 3D H1=cap4, curved theta d^2=0 or replacement of
SAME reference completion/Raw/metric/operators is made.
No Lean/import/guard/probe/PC/download/network/transfer/spawn action.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261114.CoordinateCompactTopStokes074

open MeasureTheory
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ChernSimonsFunctional
open scoped BigOperators ContDiff EuclideanSpace

/-- Auxiliary ordered coordinate formula for the top coefficient of d beta.
It is not a definition of a new actual-cap exterior derivative. -/
def coordinateTopDerivative (β : Fin 4 → E4 → ℂ) (x : E4) : ℂ :=
  ∑ i : Fin 4, (-1 : ℝ) ^ i.val •
    fderiv ℝ (β i) x (EuclideanSpace.single i (1 : ℝ))

/-- Integrability is DERIVED from smooth compact coefficients and Haar,
including each signed term before finite-sum integral linearity is used. -/
theorem coordinateTopDerivative_integrable
    {μ : Measure E4} [μ.IsAddHaarMeasure]
    (β : Fin 4 → E4 → ℂ) (hβ : ∀ i, ContDiff ℝ ∞ (β i))
    (hsβ : ∀ i, HasCompactSupport (β i)) :
    Integrable (coordinateTopDerivative β) μ := by
  classical
  have hterm (i : Fin 4) :
      Integrable (fun x : E4 => (-1 : ℝ) ^ i.val •
        fderiv ℝ (β i) x (EuclideanSpace.single i (1 : ℝ))) μ :=
    MeasureTheory.Integrable.smul ((-1 : ℝ) ^ i.val)
      (compactDirectionalDerivative_integrable (μ := μ) (hβ i) (hsβ i)
        (EuclideanSpace.single i (1 : ℝ)))
  change Integrable (fun x : E4 => ∑ i : Fin 4, (-1 : ℝ) ^ i.val •
    fderiv ℝ (β i) x (EuclideanSpace.single i (1 : ℝ))) μ
  exact MeasureTheory.integrable_finsetSum (Finset.univ : Finset (Fin 4))
    (fun i _ => hterm i)

/-- The actual signed coordinate top trace kills these compact exact
coefficients. All finite linearity hypotheses are proved, not supplied. -/
theorem integral_coordinateTopDerivative_eq_zero
    {μ : Measure E4} [μ.IsAddHaarMeasure]
    (β : Fin 4 → E4 → ℂ) (hβ : ∀ i, ContDiff ℝ ∞ (β i))
    (hsβ : ∀ i, HasCompactSupport (β i)) :
    (∫ x : E4, coordinateTopDerivative β x ∂μ) = 0 := by
  classical
  have hterm (i : Fin 4) :
      Integrable (fun x : E4 => (-1 : ℝ) ^ i.val •
        fderiv ℝ (β i) x (EuclideanSpace.single i (1 : ℝ))) μ :=
    MeasureTheory.Integrable.smul ((-1 : ℝ) ^ i.val)
      (compactDirectionalDerivative_integrable (μ := μ) (hβ i) (hsβ i)
        (EuclideanSpace.single i (1 : ℝ)))
  change (∫ x : E4, ∑ i : Fin 4, (-1 : ℝ) ^ i.val •
    fderiv ℝ (β i) x (EuclideanSpace.single i (1 : ℝ)) ∂μ) = 0
  calc
    _ = ∑ i : Fin 4, ∫ x : E4, (-1 : ℝ) ^ i.val •
        fderiv ℝ (β i) x (EuclideanSpace.single i (1 : ℝ)) ∂μ := by
      exact MeasureTheory.integral_finsetSum (Finset.univ : Finset (Fin 4))
        (fun i _ => hterm i)
    _ = ∑ i : Fin 4, (-1 : ℝ) ^ i.val •
        (∫ x : E4, fderiv ℝ (β i) x (EuclideanSpace.single i (1 : ℝ)) ∂μ) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact MeasureTheory.integral_smul ((-1 : ℝ) ^ i.val)
        (fun x : E4 => fderiv ℝ (β i) x (EuclideanSpace.single i (1 : ℝ)))
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [integral_compactDirectionalDerivative_eq_zero (μ := μ)
        (hβ i) (hsβ i) (EuclideanSpace.single i (1 : ℝ))]
      exact smul_zero _

end KnotHolonomy.ContractRevision20261114.CoordinateCompactTopStokes074
