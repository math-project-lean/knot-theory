import Mathlib.Analysis.Normed.Operator.Compact
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SameRoughBodyCommutators

noncomputable section
open ContinuousLinearMap
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SameReferenceBodyCommutators

/-- The same forward/reverse physical reference rows and the one original
native cutoff commutator give both local sharp rows. The source return,
target return, and the single sharp factor are kept fixed. Their products
are exactly the original square cutoffs used by the finite partition. -/
theorem the_same_actual_reference_maps_keep_both_sharp_commutators_and_square_cutoffs
    {X Y XL YL H : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup XL] [NormedSpace ℝ XL]
    [NormedAddCommGroup YL] [NormedSpace ℝ YL]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Pref : X →L[ℝ] Y) (Pper : XL →L[ℝ] YL)
    (B : X →L[ℝ] XL) (R : XL →L[ℝ] X)
    (M : X →L[ℝ] X) (MY : Y →L[ℝ] Y)
    (T : Y →L[ℝ] YL) (N : YL →L[ℝ] Y)
    (J : X →L[ℝ] H) (D : H →L[ℝ] Y)
    (hJ : IsCompactOperator J)
    (hSource : R.comp B = M)
    (hTarget : (MY.comp N).comp T = MY)
    (hForward : Pper.comp B = T.comp (Pref.comp M))
    (hReverse : MY.comp (Pref.comp R) = (MY.comp N).comp Pper)
    (hCutoff : Pref.comp M = MY.comp Pref + D.comp J) :
    (M.comp R).comp B = M.comp M ∧
    (MY.comp N).comp (T.comp MY) = MY.comp MY ∧
    (T.comp MY).comp Pref = Pper.comp B - (T.comp D).comp J ∧
    Pref.comp (M.comp R) = (MY.comp N).comp Pper + D.comp (J.comp R) ∧
    IsCompactOperator J ∧ IsCompactOperator (J.comp R) := by
  have hGlobal : Pper.comp B = (T.comp MY).comp Pref + (T.comp D).comp J := by
    rw [hForward,hCutoff,ContinuousLinearMap.comp_add,
      ←ContinuousLinearMap.comp_assoc,←ContinuousLinearMap.comp_assoc]
  have hLocal : Pref.comp (M.comp R) = (MY.comp N).comp Pper + D.comp (J.comp R) := by
    rw [←ContinuousLinearMap.comp_assoc,hCutoff,ContinuousLinearMap.add_comp,
      ContinuousLinearMap.comp_assoc,ContinuousLinearMap.comp_assoc,hReverse]
  refine ⟨?_,?_,?_,hLocal,hJ,hJ.comp_clm R⟩
  · rw [ContinuousLinearMap.comp_assoc,hSource]
  · rw [←ContinuousLinearMap.comp_assoc,hTarget]
  · rw [hGlobal]
    abel

/-- Adding the same compact original reference difference changes neither
of the sharp factors in these two rows. Its actual cutoff locality is used
in both directions, and no rough coefficient is treated as an L2 multiplier. -/
theorem the_same_actual_reference_packet_supplies_both_rough_sharp_rows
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
    (J : X →L[ℝ] H) (D : H →L[ℝ] Y)
    (hJ : IsCompactOperator J) (hK : IsCompactOperator K)
    (hSource : R.comp B = M)
    (hTarget : (MY.comp N).comp T = MY)
    (hForward : Pper.comp B = T.comp (Pref.comp M))
    (hReverse : MY.comp (Pref.comp R) = (MY.comp N).comp Pper)
    (hCutoff : Pref.comp M = MY.comp Pref + D.comp J)
    (hDifference : K.comp M = MY.comp K) :
    let Pi := Pper + T.comp (K.comp R)
    (T.comp MY).comp (Pref+K) = Pi.comp B - (T.comp D).comp J ∧
    (Pref+K).comp (M.comp R) = (MY.comp N).comp Pi + D.comp (J.comp R) ∧
    IsCompactOperator (T.comp (K.comp R)) ∧
    IsCompactOperator J ∧ IsCompactOperator (J.comp R) := by
  intro Pi
  obtain ⟨_hSourceSquare,_hTargetSquare,hGlobal,hLocal,_hJ,hJR⟩ :=
    the_same_actual_reference_maps_keep_both_sharp_commutators_and_square_cutoffs
      Pref Pper B R M MY T N J D hJ hSource hTarget hForward hReverse hCutoff
  obtain ⟨hG,hL⟩ :=
    OriginalASDMeasuredPRO002SameRoughBodyCommutators.the_same_actual_rough_correction_preserves_both_sharp_commutator_factors
        Pref K Pper B R M MY T N J (J.comp R) (T.comp D) D
        hSource hTarget hDifference hGlobal hLocal
  exact ⟨hG,hL,(hK.comp_clm R).clm_comp T,hJ,hJR⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SameReferenceBodyCommutators
