import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeAlgebra

noncomputable section
open Function
open scoped BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeConnectionAction

open OriginalASDRegularSourcePRO002HigherHodgeAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def alternatingLinear : (Fin 4 → Fin 4 → V) →ₗ[ℝ] (Fin 4 → Fin 4 → V) where
  toFun := antisymmetricRow
  map_add' := by intro T U; funext i j; simp only [antisymmetricRow, Pi.add_apply]; abel
  map_smul' := by intro s T; funext i j; simp only [antisymmetricRow, Pi.smul_apply, smul_sub]; rfl

def hodgeLinear : (Fin 4 → Fin 4 → V) →ₗ[ℝ] (Fin 4 → Fin 4 → V) where
  toFun := hodgeRow
  map_add' := by
    intro T U
    funext i j
    simp only [hodgeRow, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro s T
    funext i j
    simp only [hodgeRow, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact smul_comm _ _ _

def projectedLinear (s : ℝ) : (Fin 4 → Fin 4 → V) →ₗ[ℝ] (Fin 4 → Fin 4 → V) :=
  (1 / 2 : ℝ) • (alternatingLinear + s • hodgeLinear.comp alternatingLinear)

theorem projectedLinear_value (s : ℝ) (T : Fin 4 → Fin 4 → V) (i j : Fin 4) :
    projectedLinear s T i j = (1 / 2 : ℝ) •
      (antisymmetricRow T i j + s • hodgeRow (antisymmetricRow T) i j) := rfl

def twoSlotLinear (w : Fin 4 → Fin 4 → ℝ) :
    (Fin 4 → Fin 4 → V) →ₗ[ℝ] (Fin 4 → Fin 4 → V) where
  toFun := twoSlotAction w
  map_add' := by
    intro T U
    funext i j
    simp only [twoSlotAction, Pi.add_apply, smul_add, Finset.sum_add_distrib]
    abel
  map_smul' := by
    intro c T
    funext i j
    change (∑ k : Fin 4, w i k • (c • T k j)) + (∑ k : Fin 4, w j k • (c • T i k)) =
      c • ((∑ k : Fin 4, w i k • T k j) + (∑ k : Fin 4, w j k • T i k))
    rw [smul_add, Finset.smul_sum, Finset.smul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro k _ <;> exact smul_comm _ _ _

theorem projectedLinear_commutes_with_skew_twoSlotAction
    (s : ℝ) (w : Fin 4 → Fin 4 → ℝ) (hw : ∀ i j, w i j = -w j i)
    (T : Fin 4 → Fin 4 → V) :
    projectedLinear s (twoSlotAction w T) = twoSlotAction w (projectedLinear s T) := by
  have ha := antisymmetricRow_twoSlotAction w T
  have hh := hodgeRow_commutes_with_skew_twoSlotAction w hw T
  change (1 / 2 : ℝ) • (antisymmetricRow (twoSlotAction w T) +
      s • hodgeRow (antisymmetricRow (twoSlotAction w T))) =
    twoSlotLinear w ((1 / 2 : ℝ) • (antisymmetricRow T + s • hodgeRow (antisymmetricRow T)))
  rw [ha, map_smul, map_add, map_smul, hh]
  rfl

/-- The unchanged order of every prefix slot is retained; only the final two
tensor slots are projected. This is the correction term in the actual
anchored-frame first covariant tensor formula. -/
def allSlotCorrection (p : ℕ) (w : Fin 4 → Fin 4 → ℝ)
    (T : (Fin p → Fin 4) → Fin 4 → Fin 4 → V) (β : Fin p → Fin 4) :
    Fin 4 → Fin 4 → V :=
  (∑ j : Fin p, ∑ l : Fin 4, w (β j) l • T (Function.update β j l)) +
    twoSlotAction w (T β)

theorem projected_last_slots_commute_with_all_covariant_slot_corrections
    (p : ℕ) (s : ℝ) (w : Fin 4 → Fin 4 → ℝ) (hw : ∀ i j, w i j = -w j i)
    (T : (Fin p → Fin 4) → Fin 4 → Fin 4 → V) (β : Fin p → Fin 4) :
    projectedLinear s (allSlotCorrection p w T β) =
      allSlotCorrection p w (fun γ => projectedLinear s (T γ)) β := by
  simp only [allSlotCorrection, map_add, map_sum, map_smul,
    projectedLinear_commutes_with_skew_twoSlotAction s w hw]

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- A real-linear coefficient action commutes with the same original finite
antisymmetrization and signed Hodge coefficients. -/
theorem real_linear_coefficient_action_commutes_with_projected_rows
    (L : V →ₗ[ℝ] W) (s : ℝ) (T : Fin 4 → Fin 4 → V) (i j : Fin 4) :
    L (projectedLinear s T i j) = projectedLinear s (fun k l => L (T k l)) i j := by
  simp only [projectedLinear_value, antisymmetricRow, hodgeRow, map_smul,
    map_add, map_sub, map_sum]

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeConnectionAction
