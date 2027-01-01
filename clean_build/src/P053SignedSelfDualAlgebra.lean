import GeometrySelfDualAlgebra

/-! Actual signed Hodge eigenspaces retain the original six-slot order
and half-ordered target normalization. The original sign is a coefficient,
so no positive-orientation assumption is needed for the raw atlas. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open Set Function
open scoped BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261109.SourceOrientedHodgeModel
open KnotHolonomy.ContractRevision20261109.SourceActualEndHodgeTransport
open KnotHolonomy.FullContracts20261013.ASDGeometry
open P038Geometry
namespace P053.SignedSelfDual
universe u v
variable {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]

def coefficients (ε : ℝ) (a : Fin 3 → V) : Fin 6 → V :=
  ![a 0,a 1,a 2,ε • a 0,ε • a 1,ε • a 2]

theorem coefficients_fixed (ε : ℝ) (hε : ε^2 = 1) (a : Fin 3 → V) :
    ε • actualTwoFormCoefficientHodge (coefficients ε a) = coefficients ε a := by
  funext k
  fin_cases k <;> simp [coefficients,actualTwoFormCoefficientHodge,complementaryPair,smul_smul,← sq,hε]

theorem firstThree_coefficients (ε : ℝ) (a : Fin 3 → V) :
    firstThree (coefficients ε a) = a := by
  funext j
  fin_cases j <;> rfl

theorem coefficients_firstThree (ε : ℝ) (c : Fin 6 → V)
    (hc : ε • actualTwoFormCoefficientHodge c = c) :
    coefficients ε (firstThree c) = c := by
  have h3 := congrFun hc 3
  have h4 := congrFun hc 4
  have h5 := congrFun hc 5
  change ε • c 0 = c 3 at h3
  change ε • c 1 = c 4 at h4
  change ε • c 2 = c 5 at h5
  funext k
  fin_cases k
  · rfl
  · rfl
  · rfl
  · exact h3
  · exact h4
  · exact h5

def coefficientsCLM (ε : ℝ) : (Fin 3 → V) →L[ℝ] (Fin 6 → V) where
  toFun := coefficients ε
  map_add' := by intro a b; funext k; fin_cases k <;> simp [coefficients,smul_add]
  map_smul' := by
    intro t a
    funext k
    fin_cases k <;> first | rfl | exact smul_comm _ _ _
  cont := by
    apply continuous_pi
    intro k
    fin_cases k <;> first | exact continuous_apply _ | exact (continuous_apply _).const_smul _

theorem coefficients_norm_sq (ε : ℝ) (hε : ε^2 = 1) (a : Fin 3 → V) :
    (∑ k : Fin 6, ‖coefficients ε a k‖^2) = 2 * ∑ j : Fin 3, ‖a j‖^2 := by
  norm_num [coefficients,Fin.sum_univ_succ,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,hε]
  ring

section Frame
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (b : Module.Basis (Fin 4) ℝ E)
  (star : (E [⋀^Fin 2]→L[ℝ] V) →L[ℝ] (E [⋀^Fin 2]→L[ℝ] V))
  (ε : ℝ) (hε : ε^2 = 1)
  (readback : ∀ T, actualTwoFormFrameCoefficient (star T) b =
    ε • actualTwoFormCoefficientHodge (actualTwoFormFrameCoefficient T b))

def fixed : Submodule ℝ (E [⋀^Fin 2]→L[ℝ] V) where
  carrier := {T | star T = T}
  zero_mem' := map_zero star
  add_mem' := by
    intro T U hT hU
    change star T = T at hT
    change star U = U at hU
    change star (T + U) = T + U
    rw [map_add,hT,hU]
  smul_mem' := by
    intro t T hT
    change star T = T at hT
    change star (t • T) = t • T
    rw [map_smul,hT]

def coordinates : fixed star ≃ₗ[ℝ] (Fin 3 → V) where
  toFun T := firstThree (actualTwoFormFrameCoefficient T.val b)
  invFun a := ⟨formOfCoefficients b (coefficients ε a),by
    change star (formOfCoefficients b (coefficients ε a)) = _
    apply actualTwoFormFrameCoefficient_injective b
    rw [readback,formOfCoefficients_readback]
    exact coefficients_fixed ε hε a⟩
  left_inv T := by
    apply Subtype.ext
    apply actualTwoFormFrameCoefficient_injective b
    rw [formOfCoefficients_readback]
    apply coefficients_firstThree
    rw [← readback]
    exact congrArg (fun U => actualTwoFormFrameCoefficient U b) T.property
  right_inv a := by
    change firstThree (actualTwoFormFrameCoefficient (formOfCoefficients b (coefficients ε a)) b) = a
    rw [formOfCoefficients_readback,firstThree_coefficients]
  map_add' := by intro T U; funext k; fin_cases k <;> rfl
  map_smul' := by intro t T; funext k; fin_cases k <;> rfl

end Frame
#print axioms coefficients_fixed
#print axioms coefficients_norm_sq
#print axioms coordinates
end P053.SignedSelfDual
