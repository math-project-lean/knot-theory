import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.IF03

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set MeasureTheory
open scoped ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1

/-- Literal unscaled integration in the original IF01 coordinates. -/
def coefficientIntegral (k : ℕ)
    (a : IF01.Coordinates k → (IF01.Coordinates k) [⋀^Fin k]→L[ℝ] ℂ) : ℂ :=
  ∫ y in IF01.coordinateSimplex k, a y (Pi.basisFun ℝ (Fin k))

theorem coefficientIntegral_congr (k : ℕ)
    (a b : IF01.Coordinates k → (IF01.Coordinates k) [⋀^Fin k]→L[ℝ] ℂ)
    (h : EqOn a b (IF01.coordinateSimplex k)) :
    coefficientIntegral k a = coefficientIntegral k b := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (IF01.coordinateSimplex_isCompact k).isClosed.measurableSet]
    with y hy
  rw [h hy]

theorem coefficient_integrable (k : ℕ)
    (a : IF01.Coordinates k → (IF01.Coordinates k) [⋀^Fin k]→L[ℝ] ℂ)
    (ha : ContDiffOn ℝ ∞ a (IF01.coordinateSimplex k)) :
    IntegrableOn (fun y => a y (Pi.basisFun ℝ (Fin k)))
      (IF01.coordinateSimplex k) volume := by
  apply ContinuousOn.integrableOn_compact (IF01.coordinateSimplex_isCompact k)
  exact ha.continuousOn.eval_const _

theorem coefficientIntegral_add (k : ℕ)
    (a b : IF01.Coordinates k → (IF01.Coordinates k) [⋀^Fin k]→L[ℝ] ℂ)
    (ha : ContDiffOn ℝ ∞ a (IF01.coordinateSimplex k))
    (hb : ContDiffOn ℝ ∞ b (IF01.coordinateSimplex k)) :
    coefficientIntegral k (a+b) = coefficientIntegral k a + coefficientIntegral k b := by
  unfold coefficientIntegral
  simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply]
  exact integral_add (coefficient_integrable k a ha) (coefficient_integrable k b hb)

theorem coefficientIntegral_smul (k : ℕ) (c : ℂ)
    (a : IF01.Coordinates k → (IF01.Coordinates k) [⋀^Fin k]→L[ℝ] ℂ) :
    coefficientIntegral k (c • a) = c • coefficientIntegral k a := by
  unfold coefficientIntegral
  simp only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply]
  exact integral_smul c _

/-- The IF03 face is the literal omission of the indicated vertex. -/
theorem coordinateFace_toBarycentric (k : ℕ) (i : Fin (k+2))
    (u : IF01.Coordinates k) :
    IF03.toBarycentric (k+1) (IF03.coordinateFace k i u) =
      IF03.affineFace k i (IF03.toBarycentric k u) := by
  have hs : ∑ j, IF03.affineFace k i (IF03.toBarycentric k u) j = 1 := by
    rw [IF03.affineFace_sum]
    simp [IF03.toBarycentric, Fin.sum_univ_succ]
  rw [Fin.sum_univ_succ] at hs
  ext j
  refine Fin.cases ?_ (fun j => rfl) j
  change 1 - ∑ j : Fin (k+1),
    IF03.affineFace k i (IF03.toBarycentric k u) j.succ =
      IF03.affineFace k i (IF03.toBarycentric k u) 0
  linarith

def coordinateFacePullback (k r : ℕ) (i : Fin (k+2))
    (a : IF01.Coordinates (k+1) → (IF01.Coordinates (k+1)) [⋀^Fin r]→L[ℝ] ℂ) :
    IF01.Coordinates k → (IF01.Coordinates k) [⋀^Fin r]→L[ℝ] ℂ :=
  fun y => (a (IF03.coordinateFace k i y)).compContinuousLinearMap
    (IF03.coordinateFaceDerivative k i)

theorem coordinateFace_contDiff (k : ℕ) (i : Fin (k+2)) :
    ContDiff ℝ ∞ (IF03.coordinateFace k i) := by
  have he : IF03.coordinateFace k i = fun y =>
      IF03.coordinateFace k i 0 + IF03.coordinateFaceDerivative k i y := by
    funext y
    exact IF03.coordinateFace_affine k i y
  rw [he]
  exact contDiff_const.add (IF03.coordinateFaceDerivative k i).contDiff

theorem original_boundaryIntegral_eq (k : ℕ)
    (a : IF01.Coordinates (k+1) → (IF01.Coordinates (k+1)) [⋀^Fin k]→L[ℝ] ℂ) :
    IF03.boundaryIntegral k a =
      ∑ i : Fin (k+2), IF03.faceSign i.val •
        coefficientIntegral k (coordinateFacePullback k k i a) := by
  simp only [IF03.boundaryIntegral, coefficientIntegral, coordinateFacePullback,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    IF03.faceCoefficient, Function.comp_def, Pi.basisFun_apply]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
