import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
import Mathlib.Analysis.Normed.Operator.Banach

noncomputable section
open Set Function MeasureTheory ContinuousLinearMap
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open scoped Topology ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open private FirstGraph FirstSpace firstRead firstDeriv wordGraph_closed wordRead_injective
  wordFirst wordFirst_read wordZero wordZero_read word_lift_of_first_derivatives
  prependWord emptyWord from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAdjointAndHigherBodyGraph
open private read0_injective from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- The fixed Riesz-parametrix parent's original zero-plus-four-slot graph. -/
abbrev ActualFirstBodySpace := PiLp 2 (fun _ : Option (Fin 4) => PeriodicBodyL2)
abbrev actualRieszFirstBodyGraph : Submodule ℝ ActualFirstBodySpace := FirstGraph
abbrev actualRieszFirstBodyValue : actualRieszFirstBodyGraph →L[ℝ] PeriodicBodyL2 := firstRead

/-- This is the parent's literal ordered word, of length one and direction j. -/
def actualBodyFirstWord (j : Fin 4) : BodyWords 1 := prependWord 0 j (emptyWord 0)

theorem actualBodyFirstWord_length (j : Fin 4) :
    (actualBodyFirstWord j).1.val = 1 := rfl

theorem actualBodyFirstWord_direction (j : Fin 4) :
    (actualBodyFirstWord j).2 ⟨0, by rw [actualBodyFirstWord_length]; decide⟩ = j := rfl

/-- The existing parent's actual map, retaining all twelve fiber coordinates. -/
def actualWordToFirstBody : actualPeriodicBodyGraph 1 →L[ℝ] actualRieszFirstBodyGraph :=
  wordFirst 0

theorem actualWordToFirstBody_zero (u : actualPeriodicBodyGraph 1) :
    actualRieszFirstBodyValue (actualWordToFirstBody u) = actualPeriodicBodyValue 1 u :=
  wordFirst_read 0 u

theorem actualWordToFirstBody_derivative (u : actualPeriodicBodyGraph 1) (j : Fin 4) :
    (actualWordToFirstBody u : ActualFirstBodySpace).ofLp (some j) =
      (u : PeriodicWordSpace 1).ofLp (actualBodyFirstWord j) := rfl

theorem actualWordToFirstBody_bijective : Function.Bijective actualWordToFirstBody := by
  constructor
  · intro u v huv
    apply wordRead_injective 1
    exact (actualWordToFirstBody_zero u).symm.trans
      ((congrArg actualRieszFirstBodyValue huv).trans (actualWordToFirstBody_zero v))
  · intro u
    obtain ⟨z, hz⟩ := word_lift_of_first_derivatives 0 u
      (fun j => wordZero (firstDeriv j u)) (fun j => wordZero_read (firstDeriv j u))
    refine ⟨z, ?_⟩
    apply read0_injective
    exact (actualWordToFirstBody_zero z).trans hz

/-- No new local graph is selected: this is the bounded equivalence between
the two fixed parent graphs already used by the native read and Riesz inverse. -/
def actualFirstBodyGraphEquiv : actualPeriodicBodyGraph 1 ≃L[ℝ] actualRieszFirstBodyGraph := by
  letI : CompleteSpace (actualPeriodicBodyGraph 1) := (wordGraph_closed 1).completeSpace_coe
  exact ContinuousLinearEquiv.ofBijective actualWordToFirstBody
    (LinearMap.ker_eq_bot.mpr actualWordToFirstBody_bijective.1)
    (LinearMap.range_eq_top.mpr actualWordToFirstBody_bijective.2)

theorem actualFirstBodyGraphEquiv_apply (u : actualPeriodicBodyGraph 1) :
    actualFirstBodyGraphEquiv u = actualWordToFirstBody u := rfl

theorem actualFirstBodyGraphEquiv_return_zero (u : actualRieszFirstBodyGraph) :
    actualPeriodicBodyValue 1 (actualFirstBodyGraphEquiv.symm u) =
      actualRieszFirstBodyValue u := by
  exact congrArg actualRieszFirstBodyValue (actualFirstBodyGraphEquiv.apply_symm_apply u)

theorem actualFirstBodyGraphEquiv_return_derivative
    (u : actualRieszFirstBodyGraph) (j : Fin 4) :
    (actualFirstBodyGraphEquiv.symm u : PeriodicWordSpace 1).ofLp (actualBodyFirstWord j) =
      (u : ActualFirstBodySpace).ofLp (some j) := by
  exact congrArg (fun v : actualRieszFirstBodyGraph =>
    (v : ActualFirstBodySpace).ofLp (some j)) (actualFirstBodyGraphEquiv.apply_symm_apply u)

/-- The original parent Riesz maps retain both exact defects on the same
ordered graph used by the native body read.  This is graph transport only;
native admission and the geometric input supplying P, RL and RR stay separate. -/
theorem same_actual_first_graph_parametrices_have_their_exact_ordered_graph_defects
    (P : actualRieszFirstBodyGraph →L[ℝ] PeriodicBodyL2)
    (RL RR : PeriodicBodyL2 →L[ℝ] actualRieszFirstBodyGraph)
    (hLeft : IsCompactOperator (ContinuousLinearMap.id ℝ actualRieszFirstBodyGraph - RL.comp P))
    (hRight : IsCompactOperator (ContinuousLinearMap.id ℝ PeriodicBodyL2 - P.comp RR)) :
    let e := actualFirstBodyGraphEquiv.toContinuousLinearMap;
    let ei := actualFirstBodyGraphEquiv.symm.toContinuousLinearMap;
    let Pw := P.comp e;
    let RLw := ei.comp RL;
    let RRw := ei.comp RR;
    ContinuousLinearMap.id ℝ (actualPeriodicBodyGraph 1) - RLw.comp Pw =
      ei.comp ((ContinuousLinearMap.id ℝ actualRieszFirstBodyGraph - RL.comp P).comp e) ∧
    ContinuousLinearMap.id ℝ PeriodicBodyL2 - Pw.comp RRw =
      ContinuousLinearMap.id ℝ PeriodicBodyL2 - P.comp RR ∧
    IsCompactOperator (ContinuousLinearMap.id ℝ (actualPeriodicBodyGraph 1) - RLw.comp Pw) ∧
    IsCompactOperator (ContinuousLinearMap.id ℝ PeriodicBodyL2 - Pw.comp RRw) := by
  dsimp only
  have hLeftEq :
      ContinuousLinearMap.id ℝ (actualPeriodicBodyGraph 1) -
        (actualFirstBodyGraphEquiv.symm.toContinuousLinearMap.comp RL).comp
          (P.comp actualFirstBodyGraphEquiv.toContinuousLinearMap) =
      actualFirstBodyGraphEquiv.symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.id ℝ actualRieszFirstBodyGraph - RL.comp P).comp
          actualFirstBodyGraphEquiv.toContinuousLinearMap) := by
    ext x : 1
    change x - actualFirstBodyGraphEquiv.symm (RL (P (actualFirstBodyGraphEquiv x))) =
      actualFirstBodyGraphEquiv.symm
        (actualFirstBodyGraphEquiv x - RL (P (actualFirstBodyGraphEquiv x)))
    rw [map_sub, actualFirstBodyGraphEquiv.symm_apply_apply]
  have hRightEq :
      ContinuousLinearMap.id ℝ PeriodicBodyL2 -
        (P.comp actualFirstBodyGraphEquiv.toContinuousLinearMap).comp
          (actualFirstBodyGraphEquiv.symm.toContinuousLinearMap.comp RR) =
      ContinuousLinearMap.id ℝ PeriodicBodyL2 - P.comp RR := by
    ext x : 1
    change x - P (actualFirstBodyGraphEquiv (actualFirstBodyGraphEquiv.symm (RR x))) =
      x - P (RR x)
    rw [actualFirstBodyGraphEquiv.apply_symm_apply]
  refine ⟨hLeftEq, hRightEq, ?_, ?_⟩
  · rw [hLeftEq]
    exact (hLeft.comp_clm actualFirstBodyGraphEquiv.toContinuousLinearMap).clm_comp
      actualFirstBodyGraphEquiv.symm.toContinuousLinearMap
  · rw [hRightEq]
    exact hRight

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
