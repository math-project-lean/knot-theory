import P026GeneralCartan
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter
open scoped Topology ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026ArrowCurvature
universe u v
variable {X : Type u} {V : Type v}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Exact linear alternation map, retaining the inherited coefficient field. -/
def alternatizationLinear :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => X) V →ₗ[ℝ]
      ContinuousAlternatingMap ℝ X V (Fin 2) where
  toFun := ContinuousMultilinearMap.alternatization
  map_add' := ContinuousMultilinearMap.alternatization.map_add
  map_smul' c T := by
    apply ContinuousAlternatingMap.ext
    intro v
    simp only [ContinuousMultilinearMap.alternatization_apply_apply,
      ContinuousMultilinearMap.smul_apply, RingHom.id_apply,
      ContinuousAlternatingMap.smul_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro sigma hsigma
    exact smul_comm _ _ _

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ V]

local instance : FiniteDimensional ℝ
    (ContinuousMultilinearMap ℝ (fun _ : Fin 2 => X) V) :=
  FiniteDimensional.of_injective ContinuousMultilinearMap.toMultilinearMapLinear
    ContinuousMultilinearMap.toMultilinearMap_injective

def alternatingProjection :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => X) V →L[ℝ]
      ContinuousAlternatingMap ℝ X V (Fin 2) :=
  (1 / 2 : ℝ) • alternatizationLinear.toContinuousLinearMap

theorem alternatingProjection_right_inverse (T : ContinuousAlternatingMap ℝ X V (Fin 2)) :
    alternatingProjection T.toContinuousMultilinearMap = T := by
  have h : ContinuousMultilinearMap.alternatization T.toContinuousMultilinearMap =
      (2 : ℝ) • T := by
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    rw [ContinuousMultilinearMap.alternatization_apply_toAlternatingMap]
    change MultilinearMap.alternatization T.toAlternatingMap.toMultilinearMap =
      (2 : ℝ) • T.toAlternatingMap
    rw [AlternatingMap.coe_alternatization]
    norm_num [Fintype.card_fin, two_nsmul, two_smul]
  change (1 / 2 : ℝ) • ContinuousMultilinearMap.alternatization T.toContinuousMultilinearMap = T
  rw [h, smul_smul]
  norm_num

/-- Smoothness of the actual alternating tensor follows from the smooth
underlying multilinear curvature, using a fixed linear projection. -/
theorem alternating_smooth_of_multilinear {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : Y → ContinuousAlternatingMap ℝ X V (Fin 2)) (U : Set Y)
    (hT : ContDiffOn ℝ ∞ (fun x => (T x).toContinuousMultilinearMap) U) :
    ContDiffOn ℝ ∞ T U := by
  have h := alternatingProjection.contDiff.comp_contDiffOn hT
  simpa only [Function.comp_def, alternatingProjection_right_inverse] using h

#print axioms alternating_smooth_of_multilinear
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026ArrowCurvature
