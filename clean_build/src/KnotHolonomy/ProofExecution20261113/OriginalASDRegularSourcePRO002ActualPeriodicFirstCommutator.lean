import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence

noncomputable section
open Set Function Filter MeasureTheory ContinuousLinearMap
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

open private coefficientMultiplier coefficientMultiplier_value periodicDifferential
  graphDerivative graphMultiplier graphMultiplier_values read0 lattice
  actual_graph_compact_inclusions from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualPeriodicFirstCommutator

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local notation "End12" => BodyValue →L[ℝ] BodyValue
local notation "H" => PeriodicBodyL2
local notation "X" => actualRieszFirstBodyGraph

/-- The original coefficient multipliers compose as their actual pointwise
matrix coefficients, on the same physical torus and all twelve components. -/
theorem actual_coefficient_multipliers_have_their_same_pointwise_composition
    (A B : Model 4 → End12) (hA : Continuous A) (hB : Continuous B) :
    (coefficientMultiplier A hA).comp (coefficientMultiplier B hB) =
      coefficientMultiplier (fun x => (A x).comp (B x)) (hA.clm_comp hB) := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [coefficientMultiplier_value A hA (coefficientMultiplier B hB u),
    coefficientMultiplier_value B hB u,
    coefficientMultiplier_value (fun x => (A x).comp (B x)) (hA.clm_comp hB) u]
    with z hAB hBz hComp
  change coefficientMultiplier A hA (coefficientMultiplier B hB u) z = _
  rw [hAB,hBz,hComp]
  rfl

def actualScalarCutoffMatrix (χ : Model 4 → ℝ) (x : Model 4) : End12 :=
  χ x • ContinuousLinearMap.id ℝ BodyValue

theorem actualScalarCutoffMatrix_smooth (χ : Model 4 → ℝ)
    (hχ : ContDiff ℝ ∞ χ) : ContDiff ℝ ∞ (actualScalarCutoffMatrix χ) :=
  hχ.smul contDiff_const

theorem actual_coefficient_multiplier_commutes_with_the_same_scalar_cutoff
    (A : Model 4 → End12) (hA : Continuous A) (χ : Model 4 → ℝ)
    (hχ : Continuous χ) :
    (coefficientMultiplier A hA).comp
        (coefficientMultiplier (actualScalarCutoffMatrix χ) (hχ.smul continuous_const)) =
      (coefficientMultiplier (actualScalarCutoffMatrix χ) (hχ.smul continuous_const)).comp
        (coefficientMultiplier A hA) := by
  rw [actual_coefficient_multipliers_have_their_same_pointwise_composition,
    actual_coefficient_multipliers_have_their_same_pointwise_composition]
  have hPoint : (fun x => (A x).comp (actualScalarCutoffMatrix χ x)) =
      (fun x => (actualScalarCutoffMatrix χ x).comp (A x)) := by
    funext x
    apply ContinuousLinearMap.ext
    intro v
    simp only [actualScalarCutoffMatrix, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.id_apply, map_smul]
  have hCongr (F G : Model 4 → End12) (hF : Continuous F) (hG : Continuous G)
      (hFG : F = G) : coefficientMultiplier F hF = coefficientMultiplier G hG := by
    subst G
    rfl
  exact hCongr _ _ _ _ hPoint

/-- The exact first-order periodic operator used by the original Riesz body
parametrix, retaining the original first graph and all twelve coefficients. -/
def actualPeriodicFirstBodyOperator (A : Fin 4 → Model 4 → End12)
    (hA : ∀ j, Continuous (A j)) (B : Model 4 → End12) (hB : Continuous B) : X →L[ℝ] H :=
  periodicDifferential A hA B hB

def actualPeriodicSourceCutoff (χ : Model 4 → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hp : ∀ n x, χ (x + lattice n) = χ x) : X →L[ℝ] X :=
  graphMultiplier (actualScalarCutoffMatrix χ) (actualScalarCutoffMatrix_smooth χ hχ)
    (by intro n x; simp only [actualScalarCutoffMatrix, hp])

def actualPeriodicTargetCutoff (χ : Model 4 → ℝ) (hχ : Continuous χ) : H →L[ℝ] H :=
  coefficientMultiplier (actualScalarCutoffMatrix χ) (hχ.smul continuous_const)

def actualPeriodicCutoffDerivativeMultiplier (χ : Model 4 → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (j : Fin 4) : H →L[ℝ] H :=
  coefficientMultiplier
    (fun x => fderiv ℝ (actualScalarCutoffMatrix χ) x (EuclideanSpace.single j 1))
    (((actualScalarCutoffMatrix_smooth χ hχ).continuous_fderiv (by simp)).clm_apply
      continuous_const)

def actualPeriodicCutoffDefectRow (A : Fin 4 → Model 4 → End12)
    (hA : ∀ j, Continuous (A j)) (χ : Model 4 → ℝ)
    (hχ : ContDiff ℝ ∞ χ) : H →L[ℝ] H :=
  ∑ j : Fin 4, (coefficientMultiplier (A j) (hA j)).comp
    (actualPeriodicCutoffDerivativeMultiplier χ hχ j)

/-- This is the actual scalar-cutoff Leibniz commutator on the original
rank-one periodic body graph. Its compact factor is the parent's proven
Fourier Rellich inclusion read0. The native geometric sIn/sOut commutators
remain a separate step. -/
theorem same_actual_periodic_first_order_cutoff_defect_factors_through_its_rellich
    (A : Fin 4 → Model 4 → End12) (hA : ∀ j, Continuous (A j))
    (B : Model 4 → End12) (hB : Continuous B)
    (χ : Model 4 → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hp : ∀ n x, χ (x + lattice n) = χ x) :
    (actualPeriodicFirstBodyOperator A hA B hB).comp (actualPeriodicSourceCutoff χ hχ hp) -
      (actualPeriodicTargetCutoff χ hχ.continuous).comp (actualPeriodicFirstBodyOperator A hA B hB) =
      (actualPeriodicCutoffDefectRow A hA χ hχ).comp actualRieszFirstBodyValue ∧
    IsCompactOperator
      ((actualPeriodicFirstBodyOperator A hA B hB).comp (actualPeriodicSourceCutoff χ hχ hp) -
        (actualPeriodicTargetCutoff χ hχ.continuous).comp (actualPeriodicFirstBodyOperator A hA B hB)) := by
  let P := actualPeriodicFirstBodyOperator A hA B hB
  let Ms := actualPeriodicSourceCutoff χ hχ hp
  let Mt := actualPeriodicTargetCutoff χ hχ.continuous
  let K := actualPeriodicCutoffDefectRow A hA χ hχ
  have hAComm (j : Fin 4) (w : H) :
      coefficientMultiplier (A j) (hA j) (Mt w) =
      Mt (coefficientMultiplier (A j) (hA j) w) :=
    congrArg (fun F : H →L[ℝ] H => F w)
      (actual_coefficient_multiplier_commutes_with_the_same_scalar_cutoff
        (A j) (hA j) χ hχ.continuous)
  have hBComm (w : H) : coefficientMultiplier B hB (Mt w) =
      Mt (coefficientMultiplier B hB w) :=
    congrArg (fun F : H →L[ℝ] H => F w)
      (actual_coefficient_multiplier_commutes_with_the_same_scalar_cutoff B hB χ hχ.continuous)
  have hLeibniz (u : X) : P (Ms u) = Mt (P u) + K (actualRieszFirstBodyValue u) := by
    have hSlots := graphMultiplier_values (actualScalarCutoffMatrix χ)
      (actualScalarCutoffMatrix_smooth χ hχ)
      (by intro n x; simp only [actualScalarCutoffMatrix, hp]) u
    have hZero : read0 (Ms u) = Mt (read0 u) := hSlots.1
    have hDeriv (j : Fin 4) : graphDerivative j (Ms u) =
        Mt (graphDerivative j u) + actualPeriodicCutoffDerivativeMultiplier χ hχ j (read0 u) :=
      hSlots.2 j
    change (∑ j : Fin 4, coefficientMultiplier (A j) (hA j) (graphDerivative j (Ms u))) +
      coefficientMultiplier B hB (read0 (Ms u)) = _
    rw [hZero]
    simp_rw [hDeriv, map_add, hAComm]
    rw [Finset.sum_add_distrib,hBComm,← map_sum]
    change Mt (∑ j : Fin 4, coefficientMultiplier (A j) (hA j) (graphDerivative j u)) +
      (∑ j : Fin 4, coefficientMultiplier (A j) (hA j)
        (actualPeriodicCutoffDerivativeMultiplier χ hχ j (read0 u))) +
      Mt (coefficientMultiplier B hB (read0 u)) =
      Mt ((∑ j : Fin 4, coefficientMultiplier (A j) (hA j) (graphDerivative j u)) +
        coefficientMultiplier B hB (read0 u)) +
      (∑ j : Fin 4, coefficientMultiplier (A j) (hA j)
        (actualPeriodicCutoffDerivativeMultiplier χ hχ j (read0 u)))
    rw [map_add]
    abel
  have hEq : P.comp Ms - Mt.comp P = K.comp actualRieszFirstBodyValue := by
    apply ContinuousLinearMap.ext
    intro u
    change P (Ms u) - Mt (P u) = K (actualRieszFirstBodyValue u)
    rw [hLeibniz]
    abel
  refine ⟨hEq, ?_⟩
  rw [hEq]
  exact actual_graph_compact_inclusions.1.clm_comp K

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualPeriodicFirstCommutator
