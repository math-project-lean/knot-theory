import GeometryTwoFormFrame
import GeometrySourceMetric

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Function
open scoped ContDiff Topology BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.FullContracts20261013.ASDGeometry

section Coefficients
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Original pair order is 01,02,03,23,31,12; the 31 slot carries the
usual minus sign of the 13 wedge. -/
def plusCoefficients (a : Fin 3 → V) : Fin 6 → V := ![a 0,a 1,a 2,a 0,a 1,a 2]
def firstThree (c : Fin 6 → V) : Fin 3 → V := ![c 0,c 1,c 2]

theorem plusCoefficients_hodge (a : Fin 3 → V) :
    actualTwoFormCoefficientHodge (plusCoefficients a) = plusCoefficients a := by
  funext k
  fin_cases k <;> rfl

theorem firstThree_plusCoefficients (a : Fin 3 → V) :
    firstThree (plusCoefficients a) = a := by
  funext j
  fin_cases j <;> rfl

theorem plusCoefficients_firstThree (c : Fin 6 → V)
    (hc : actualTwoFormCoefficientHodge c = c) : plusCoefficients (firstThree c) = c := by
  have h3 := congrFun hc 3
  have h4 := congrFun hc 4
  have h5 := congrFun hc 5
  change c 0 = c 3 at h3
  change c 1 = c 4 at h4
  change c 2 = c 5 at h5
  funext k
  fin_cases k
  · rfl
  · rfl
  · rfl
  · exact h3
  · exact h4
  · exact h5

def plusCoefficientsCLM : (Fin 3 → V) →L[ℝ] (Fin 6 → V) :=
  { toFun := plusCoefficients
    map_add' := by intro a b; funext k; fin_cases k <;> rfl
    map_smul' := by intro t a; funext k; fin_cases k <;> rfl
    cont := by
      apply continuous_pi
      intro k
      fin_cases k <;> exact continuous_apply _ }

def firstThreeCLM : (Fin 6 → V) →L[ℝ] (Fin 3 → V) :=
  { toFun := firstThree
    map_add' := by intro a b; funext k; fin_cases k <;> rfl
    map_smul' := by intro t a; funext k; fin_cases k <;> rfl
    cont := by
      apply continuous_pi
      intro k
      fin_cases k <;> exact continuous_apply _ }

/-- The sqrt(2) is forced by the genuine half-ordered target metric. -/
def normalizedTargetBlocks : (V × (Fin 3 → V)) ≃ₗ[ℝ] (Fin 4 → V) where
  toFun p := Fin.cons p.1 (fun j => Real.sqrt 2 • p.2 j)
  invFun c := (c 0,fun j => (Real.sqrt 2)⁻¹ • c j.succ)
  left_inv p := by
    apply Prod.ext
    · rfl
    · funext j
      simp only [Fin.cons_succ, smul_smul]
      rw [inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<2)), one_smul]
  right_inv c := by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · rfl
    · simp only [Fin.cons_succ, smul_smul]
      rw [mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<2)), one_smul]
  map_add' := by
    intro p q
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · rfl
    · simp only [Fin.cons_succ, Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add]
  map_smul' := by
    intro t p
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · rfl
    · simp only [Fin.cons_succ, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply]
      exact smul_comm _ _ _

variable [FiniteDimensional ℝ V]

def normalizedTargetComponents (colour : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    (V × (Fin 3 → V)) ≃L[ℝ] EuclideanSpace ℝ (Fin 12) :=
  (normalizedTargetBlocks (V:=V)).toContinuousLinearEquiv.trans
    ((ContinuousLinearEquiv.piCongrRight (fun _ => colour.toContinuousLinearEquiv)).trans
      (flattenEuclidean 4 3))

theorem normalizedTargetComponents_norm_sq
    (colour : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (p : V × (Fin 3 → V)) :
    ‖normalizedTargetComponents colour p‖ ^ 2 = ‖p.1‖ ^ 2 + 2 * ∑ j : Fin 3, ‖p.2 j‖ ^ 2 := by
  change ‖flattenEuclidean 4 3 (fun j => colour (normalizedTargetBlocks p j))‖ ^ 2 = _
  rw [flattenEuclidean_norm_sq]
  simp only [LinearIsometryEquiv.norm_map]
  rw [Fin.sum_univ_succ]
  change ‖p.1‖ ^ 2 + (∑ j : Fin 3, ‖Real.sqrt 2 • p.2 j‖ ^ 2) = _
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [Finset.mul_sum]

theorem plusCoefficients_norm_sq (a : Fin 3 → V) :
    (∑ k : Fin 6, ‖plusCoefficients a k‖ ^ 2) = 2 * ∑ j : Fin 3, ‖a j‖ ^ 2 := by
  norm_num [plusCoefficients, Fin.sum_univ_succ]
  ring

end Coefficients
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
