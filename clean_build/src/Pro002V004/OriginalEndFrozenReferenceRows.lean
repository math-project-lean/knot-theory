import Pro002V004.OriginalActualCutoffLocalSlot

noncomputable section
open Set Function MeasureTheory ContinuousLinearMap
open Pro002V004.OriginalActualCutoffLocalSlot
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

namespace Pro002V004.OriginalEndFrozenReferenceRows

/-- Actual vanishing of the frozen/reference difference on an end cutoff
keeps the original local end operator and both commutator rows unchanged.
The local operator is therefore the same minimal-Hessian cylinder model,
without adding a compact correction to its literal invertible formula. -/
theorem same_actual_end_vanishing_preserves_the_literal_reference_local_rows
    {P F X EL FL : Type*} [MeasurableSpace P]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup EL] [NormedSpace ℝ EL]
    [NormedAddCommGroup FL] [NormedSpace ℝ FL]
    (mu : Measure P) (value : X →L[ℝ] Lp F 2 mu)
    (P0 Pref : X →L[ℝ] Lp F 2 mu) (chi : P → ℝ) (Kcut : Set P)
    (M : X →L[ℝ] X) (MY : Lp F 2 mu →L[ℝ] Lp F 2 mu)
    (BS : X →L[ℝ] EL) (R : EL →L[ℝ] X)
    (T : Lp F 2 mu →L[ℝ] FL) (N : FL →L[ℝ] Lp F 2 mu)
    (Pi : EL →L[ℝ] FL) (J : X →L[ℝ] Lp F 2 mu)
    (D : Lp F 2 mu →L[ℝ] Lp F 2 mu)
    (hLocal : (P0-Pref).comp M = MY.comp (P0-Pref))
    (hZero : MY.comp (P0-Pref) = 0)
    (hRows : LocalRows mu value Pref chi Kcut Pi BS (M.comp R)
      (T.comp MY) (MY.comp N) (value.comp R) N J (J.comp R) (T.comp D) D) :
    LocalRows mu value P0 chi Kcut Pi BS (M.comp R)
      (T.comp MY) (MY.comp N) (value.comp R) N J (J.comp R) (T.comp D) D := by
  rcases hRows with ⟨hJg,hJh,hsIn,hsOut,htIn,htOut,hsSquare,htSquare,
    hLeft,hRight,hJgc,hJhc⟩
  refine ⟨hJg,hJh,hsIn,hsOut,htIn,htOut,hsSquare,htSquare,?_,?_,hJgc,hJhc⟩
  · intro x
    have h := congrArg (fun A : X →L[ℝ] Lp F 2 mu => A x) hZero
    have hSame : MY (P0 x) = MY (Pref x) := by
      apply sub_eq_zero.mp
      simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.zero_apply,map_sub] using h
    change T (MY (P0 x)) = _
    rw [hSame]
    exact hLeft x
  · intro x
    have hKM : (P0-Pref).comp M = 0 := hLocal.trans hZero
    have h := congrArg (fun A : X →L[ℝ] Lp F 2 mu => A (R x)) hKM
    have hSame : P0 (M (R x)) = Pref (M (R x)) := by
      apply sub_eq_zero.mp
      simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.zero_apply] using h
    change P0 (M (R x)) = _
    rw [hSame]
    exact hRight x

#print axioms same_actual_end_vanishing_preserves_the_literal_reference_local_rows
end Pro002V004.OriginalEndFrozenReferenceRows
