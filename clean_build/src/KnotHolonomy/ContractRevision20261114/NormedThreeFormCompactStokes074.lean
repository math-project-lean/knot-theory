import KnotHolonomy.ContractRevision20261114.CoordinateCompactTopStokes074
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Tactic

/-!
SOURCE-FIRST / NEW UNBUILT. Actual normed three-form exterior-D bridge.
The form is literally E4 -> E4 [wedge^Fin3] ->L[R] C, with the existing
continuous alternating-map carrier and existing root-level extDeriv.
The same unlifted original E4, fixed ordered frame and actual C values
are retained. Coefficient smoothness/compactness are DERIVED, not inputs.

The exact stock Basic c8bde8bf and its three calculus companions match
the controlled full source bytes. Basic.extDeriv_apply supplies the
UNSCALED alternating derivative sum, with no additional factorial. The
qualified coordinate Stokes97774 parent supplies actual Haar trace0.
This new four-head leaf itself is UNBUILT; source matching alone does
not assert a fresh stock-native family qualification.

This is normed-space exterior calculus, not yet the native cap flat-frame
adapter or physical Gram-density comparison. No actualcap measure=Haar,
physical1/n/traceone, simplex-integration/globalPD/pairing claim; no
curved theta flatness/d^2=0, new SOURCE assumption or Raw/metric change.
No Lean/import/guard/probe/PC/download/network/transfer/spawn action.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261114.NormedThreeFormCompactStokes074

open MeasureTheory
open KnotHolonomy.Dots.SharedGeometry
open CoordinateCompactTopStokes074
open scoped BigOperators ContDiff EuclideanSpace

/-- Genuine three-form evaluated at the increasing omitted-frame tuple. -/
def coordinateThreeFormCoefficients
    (α : E4 → E4 [⋀^Fin 3]→L[ℝ] ℂ) (i : Fin 4) : E4 → ℂ :=
  fun x => α x (i.removeNth (fun j : Fin 4 => EuclideanSpace.single j (1 : ℝ)))

/-- Fixed-tuple evaluation is the PUBLIC actual continuous linear map.
It derives both coefficient hypotheses needed by compact Stokes. -/
theorem coordinateThreeFormCoefficients_smooth_compact
    (α : E4 → E4 [⋀^Fin 3]→L[ℝ] ℂ)
    (hα : ContDiff ℝ ∞ α) (hsα : HasCompactSupport α) (i : Fin 4) :
    ContDiff ℝ ∞ (coordinateThreeFormCoefficients α i) ∧
      HasCompactSupport (coordinateThreeFormCoefficients α i) := by
  let L : (E4 [⋀^Fin 3]→L[ℝ] ℂ) →L[ℝ] ℂ :=
    ContinuousAlternatingMap.apply ℝ E4 ℂ
      (i.removeNth (fun j : Fin 4 => EuclideanSpace.single j (1 : ℝ)))
  change ContDiff ℝ ∞ (L ∘ α) ∧ HasCompactSupport (L ∘ α)
  exact ⟨L.contDiff.comp hα, hsα.comp_left L.map_zero⟩

/-- Exact degree3->4 application of actual extDeriv_apply. The finite
sign readback uses unit/negative-unit actions, not an assumed factor. -/
theorem extDeriv_frame_eq_coordinateTopDerivative
    (α : E4 → E4 [⋀^Fin 3]→L[ℝ] ℂ) (x : E4)
    (hα : DifferentiableAt ℝ α x) :
    extDeriv α x (fun j : Fin 4 => EuclideanSpace.single j (1 : ℝ)) =
      coordinateTopDerivative (coordinateThreeFormCoefficients α) x := by
  rw [extDeriv_apply hα]
  unfold coordinateTopDerivative
  apply Finset.sum_congr rfl
  intro i hi
  fin_cases i <;> simp [pow_succ] <;> rfl

/-- Actual normed exterior-D top coefficient is genuinely integrable and
has zero Haar trace for every compact smooth actual three-form. -/
theorem compactThreeForm_extDeriv_frame_trace
    {μ : Measure E4} [μ.IsAddHaarMeasure]
    (α : E4 → E4 [⋀^Fin 3]→L[ℝ] ℂ)
    (hα : ContDiff ℝ ∞ α) (hsα : HasCompactSupport α) :
    Integrable (fun x : E4 => extDeriv α x
      (fun j : Fin 4 => EuclideanSpace.single j (1 : ℝ))) μ ∧
    (∫ x : E4, extDeriv α x
      (fun j : Fin 4 => EuclideanSpace.single j (1 : ℝ)) ∂μ) = 0 := by
  have hβ (i : Fin 4) := coordinateThreeFormCoefficients_smooth_compact α hα hsα i
  have he : (fun x : E4 => extDeriv α x
      (fun j : Fin 4 => EuclideanSpace.single j (1 : ℝ))) =
      coordinateTopDerivative (coordinateThreeFormCoefficients α) := by
    funext x
    exact extDeriv_frame_eq_coordinateTopDerivative α x
      (hα.differentiable (by simp) x)
  constructor
  · rw [he]
    exact coordinateTopDerivative_integrable (μ := μ)
      (coordinateThreeFormCoefficients α) (fun i => (hβ i).1) (fun i => (hβ i).2)
  · exact (congrArg (fun f : E4 → ℂ => MeasureTheory.integral μ f) he).trans
      (integral_coordinateTopDerivative_eq_zero (μ := μ)
        (coordinateThreeFormCoefficients α) (fun i => (hβ i).1) (fun i => (hβ i).2))

end KnotHolonomy.ContractRevision20261114.NormedThreeFormCompactStokes074
