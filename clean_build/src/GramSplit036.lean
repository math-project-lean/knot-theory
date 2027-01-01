import TwistedMatrix

noncomputable section

open Set
open scoped BigOperators

namespace Knot036.Chart

open Gaussian
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P038Geometry

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

theorem gram_split (U : Set Plane) (g : Plane → Plane →L[ℝ] Plane →L[ℝ] ℝ)
    (hsym : ∀ z ∈ U, ∀ v w, g z v w = g z w v)
    (hpos : ∀ z ∈ U, ∀ v, v ≠ 0 → 0 < g z v v)
    (y : Plane) (hy : y ∈ U)
    (hg : g y (unit 0) (unit 2) = 0 ∧ g y (unit 0) (unit 3) = 0 ∧
      g y (unit 1) (unit 2) = 0 ∧ g y (unit 1) (unit 3) = 0 ∧
      g y (unit 2) (unit 3) = 0 ∧ g y (unit 2) (unit 2) = g y (unit 3) (unit 3)) :
    let R := (coframeField U g hsym hpos (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis y).symm
    ∃ a : ℝ, 0 < a ∧ R (unit 2) = a • unit 2 ∧ R (unit 3) = a • unit 3 ∧
      R (unit 0) 2 = 0 ∧ R (unit 0) 3 = 0 ∧ R (unit 1) 2 = 0 ∧ R (unit 1) 3 = 0 := by
  dsimp only
  obtain ⟨h02, h03, h12, h13, h23, hdiag⟩ := hg
  let e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let R := (coframeField U g hsym hpos e y).symm
  let F (j : Fin 4) := rawFrameField U g hsym hpos e j y
  let coeff (k j : Fin 4) : ℝ := g y (F k) (unit j) / g y (F k) (F k)
  change ∃ a : ℝ, 0 < a ∧ R (unit 2) = a • unit 2 ∧ R (unit 3) = a • unit 3 ∧
    R (unit 0) 2 = 0 ∧ R (unit 0) 3 = 0 ∧ R (unit 1) 2 = 0 ∧ R (unit 1) 3 = 0
  have he (j : Fin 4) : e j = unit j := by
    change (EuclideanSpace.basisFun (Fin 4) ℝ) j = EuclideanSpace.single j 1
    rw [EuclideanSpace.basisFun_apply]
  have hRec (j : Fin 4) : F j = unit j - ∑ k < j, coeff k j • F k := by
    simpa only [he] using rawFrameField_recursive U g hsym hpos e j y hy
  have hIio0 : Finset.Iio (0 : Fin 4) = ∅ := by
    ext k
    simp
  have hIio1 : Finset.Iio (1 : Fin 4) = {0} := by
    ext k
    rw [Finset.mem_Iio, Finset.mem_singleton]
    omega
  have hF0 : F 0 = unit 0 := by
    rw [hRec 0, hIio0, Finset.sum_empty, sub_zero]
  have hF1 : F 1 = unit 1 - coeff 0 1 • unit 0 := by
    rw [hRec 1, hIio1, Finset.sum_singleton, hF0]
  have hF12 : g y (F 1) (unit 2) = 0 := by
    simp only [hF1, map_sub, map_smul, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, h12, h02, smul_zero, sub_zero]
  have hF13 : g y (F 1) (unit 3) = 0 := by
    simp only [hF1, map_sub, map_smul, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, h13, h03, smul_zero, sub_zero]
  have hF2 : F 2 = unit 2 := by
    have hSum : (∑ k < (2 : Fin 4), coeff k 2 • F k) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hk' := Finset.mem_Iio.mp hk
      have hCases : k = 0 ∨ k = 1 := by omega
      rcases hCases with rfl | rfl
      · simp only [coeff, hF0, h02, zero_div, zero_smul]
      · simp only [coeff, hF12, zero_div, zero_smul]
    rw [hRec 2, hSum, sub_zero]
  have hF3 : F 3 = unit 3 := by
    have hSum : (∑ k < (3 : Fin 4), coeff k 3 • F k) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hk' := Finset.mem_Iio.mp hk
      have hCases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hCases with rfl | rfl | rfl
      · simp only [coeff, hF0, h03, zero_div, zero_smul]
      · simp only [coeff, hF13, zero_div, zero_smul]
      · simp only [coeff, hF2, h23, zero_div, zero_smul]
    rw [hRec 3, hSum, sub_zero]
  have hRead (j : Fin 4) :
      R (unit j) = (Real.sqrt (g y (F j) (F j)))⁻¹ • F j := by
    have h := coframeField_inverse_basis U g hsym hpos e y hy j
    rw [EuclideanSpace.basisFun_apply] at h
    exact h
  let a := (Real.sqrt (g y (unit 2) (unit 2)))⁻¹
  have hu : unit 2 ≠ (0 : Plane) := by
    intro h
    have h₂ := congrArg (fun v : Plane => v 2) h
    norm_num [unit, EuclideanSpace.single_apply, PiLp.zero_apply] at h₂
  have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.2 (hpos y hy (unit 2) hu))
  refine ⟨a, ha, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hF2, a] using hRead 2
  · simpa only [hF3, a, ← hdiag] using hRead 3
  · norm_num [hRead, hF0, unit, PiLp.smul_apply, EuclideanSpace.single_apply]
  · norm_num [hRead, hF0, unit, PiLp.smul_apply, EuclideanSpace.single_apply]
  · norm_num [hRead, hF1, unit, PiLp.sub_apply, PiLp.smul_apply, EuclideanSpace.single_apply]
  · norm_num [hRead, hF1, unit, PiLp.sub_apply, PiLp.smul_apply, EuclideanSpace.single_apply]

#print axioms Knot036.Chart.gram_split

end Knot036.Chart
