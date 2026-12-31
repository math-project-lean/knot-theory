import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Abel

noncomputable section
open ContinuousLinearMap
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SameRoughBodyCommutators

/-- Insert the same compact reference difference inside the local operator.
The actual native cutoff commutation and the two given cutoff roundtrips
then cancel that difference in both commutators. The sharp L2 factors are
exactly the original reference factors. No L2 multiplier bound for the rough
connection is required. -/
theorem the_same_actual_rough_correction_preserves_both_sharp_commutator_factors
    {X Y XL YL H : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup XL] [NormedSpace ℝ XL]
    [NormedAddCommGroup YL] [NormedSpace ℝ YL]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Pref K : X →L[ℝ] Y) (Pper : XL →L[ℝ] YL)
    (B : X →L[ℝ] XL) (R : XL →L[ℝ] X)
    (M : X →L[ℝ] X) (MY : Y →L[ℝ] Y)
    (T : Y →L[ℝ] YL) (N : YL →L[ℝ] Y)
    (Jg : X →L[ℝ] H) (Jh : XL →L[ℝ] H)
    (Dg : H →L[ℝ] YL) (Dh : H →L[ℝ] Y)
    (hSource : R.comp B = M)
    (hTarget : (MY.comp N).comp T = MY)
    (hCutoff : K.comp M = MY.comp K)
    (hGlobal : (T.comp MY).comp Pref = Pper.comp B - Dg.comp Jg)
    (hLocal : Pref.comp (M.comp R) = (MY.comp N).comp Pper + Dh.comp Jh) :
    let P0 := Pref + K
    let Pi := Pper + T.comp (K.comp R)
    (T.comp MY).comp P0 = Pi.comp B - Dg.comp Jg ∧
      P0.comp (M.comp R) = (MY.comp N).comp Pi + Dh.comp Jh := by
  intro P0 Pi
  have hLeftCorrection : (T.comp (K.comp R)).comp B = (T.comp MY).comp K := by
    rw [ContinuousLinearMap.comp_assoc,ContinuousLinearMap.comp_assoc,hSource,
      hCutoff,←ContinuousLinearMap.comp_assoc]
  have hRightCorrection : K.comp (M.comp R) =
      (MY.comp N).comp (T.comp (K.comp R)) := by
    rw [←ContinuousLinearMap.comp_assoc,hCutoff,ContinuousLinearMap.comp_assoc,
      ←ContinuousLinearMap.comp_assoc (MY.comp N) T (K.comp R),hTarget]
  constructor
  · change (T.comp MY).comp (Pref+K) =
      (Pper+T.comp (K.comp R)).comp B - Dg.comp Jg
    rw [ContinuousLinearMap.comp_add,ContinuousLinearMap.add_comp,hGlobal,hLeftCorrection]
    abel
  · change (Pref+K).comp (M.comp R) =
      (MY.comp N).comp (Pper+T.comp (K.comp R)) + Dh.comp Jh
    rw [ContinuousLinearMap.add_comp,ContinuousLinearMap.comp_add,hLocal,hRightCorrection]
    abel

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SameRoughBodyCommutators
