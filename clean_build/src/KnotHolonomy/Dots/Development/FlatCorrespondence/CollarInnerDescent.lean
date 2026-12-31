import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarLogDescent
import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarRadialReparam

/-! Native descent from the unrestricted inner-collar covering coordinates,
using the actual inverse radial change and the proved log-polar local lifts. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open Set Topology Filter Manifold
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Family.KnotTubeMap
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

/-- The true inverse coordinate change on the logarithmic collar domain. -/
def collarRadialUnreparam (R : ℝ) (w : CollarLogCoordinates) : CollarLogCoordinates :=
  (w.1, (collarRadialInverse R w.2.1, w.2.2))

@[simp] theorem collarRadialUnreparam_reparam (R : ℝ) (w : CollarLogCoordinates) :
    collarRadialUnreparam R (collarRadialReparam R w) = w := by
  simp [collarRadialUnreparam, collarRadialReparam]

theorem collarRadialReparam_unreparam {R : ℝ} {w : CollarLogCoordinates}
    (hw : w ∈ collarLogDomain R) :
    collarRadialReparam R (collarRadialUnreparam R w) = w := by
  simp [collarRadialUnreparam, collarRadialReparam, collarRadialCoordinate_inverse hw.2.1]

theorem collarRadialUnreparam_contDiffOn (R : ℝ) :
    ContDiffOn ℝ ∞ (collarRadialUnreparam R) (collarLogDomain R) := by
  intro w hw
  exact (contDiffAt_fst.prodMk
    (((collarRadialInverse_contDiffAt hw.2.1).comp w
      (contDiffAt_fst.comp w contDiffAt_snd)).prodMk
      (contDiffAt_snd.comp w contDiffAt_snd))).contDiffWithinAt

/-- The constructed real function downstairs, with its actual argument choices
subsequently removed by strict integer deck invariance. -/
def collarInnerDescendedFunction (R : ℝ) (Q : CollarLogCoordinates → ℝ) : Source → ℝ :=
  collarDescendedFunction (fun w => Q (collarRadialUnreparam R w))

variable (R : ℝ) (Q : CollarLogCoordinates → ℝ)
  (hdeck : ∀ w : CollarLogCoordinates, ∀ n m : ℤ,
    Q (w.1 + n * (2 * Real.pi), (w.2.1, w.2.2 + m * (2 * Real.pi))) = Q w)

include hdeck in
/-- Exact lift identity for the genuine inner-collar parametrization. -/
theorem collarInnerDescendedFunction_lift (w : CollarLogCoordinates) :
    collarInnerDescendedFunction R Q (collarInnerPolar R w) = Q w := by
  have he := collarDescendedFunction_lift R (fun y => Q (collarRadialUnreparam R y))
    (fun y _ n m => hdeck (collarRadialUnreparam R y) n m) (collarRadialReparam_mem R w)
  simpa only [collarInnerDescendedFunction, collarInnerPolar, collarRadialUnreparam_reparam] using he

include hdeck in
/-- The real descended function is genuinely smooth on the actual punctured
inner source; no global principal argument is declared smooth. -/
theorem collarInnerDescendedFunction_contMDiffOn (hQ : ContDiff ℝ ∞ Q) :
    ContMDiffOn sourceModel 𝓘(ℝ, ℝ) ∞ (collarInnerDescendedFunction R Q) (collarSourceDomain R) := by
  apply collarDescendedFunction_contMDiffOn R (fun y => Q (collarRadialUnreparam R y))
    (fun y _ n m => hdeck (collarRadialUnreparam R y) n m)
  exact hQ.comp_contDiffOn (collarRadialUnreparam_contDiffOn R)

end KnotHolonomy.Dots.Development.FlatCorrespondence
