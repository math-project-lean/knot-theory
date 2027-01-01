import CapFrames036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

namespace Knot036.Tail

open Function
open Knot036.Chart
open Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace
open KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets
open NativeInvariantSmoothing
open P038Geometry
open SC01
open Manifold
open scoped BigOperators

theorem axis_expansion {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : V →L[ℝ] V →L[ℝ] ℝ) (J : Plane →L[ℝ] (V × ℝ)) (hJ : Surjective J)
    (R : Frame4)
    (h : ∀ i j, P037MetricGluing.realProductForm g (J (frameVector R i))
      (J (frameVector R j)) = if i = j then 1 else 0) :
    let d := fun j => (J (frameVector R j)).2
    (∑ j, d j ^ 2) = 1 ∧ J (∑ j, d j • frameVector R j) = (0, 1) := by
  let d : Fin 4 → ℝ := fun j ↦ (J (frameVector R j)).2
  change (∑ j, d j ^ 2) = 1 ∧ J (∑ j, d j • frameVector R j) = (0, 1)
  obtain ⟨v, hv⟩ := hJ (0, 1)
  let a : Fin 4 → ℝ := fun j ↦ (R.symm v) j
  let w : Fin 4 → V × ℝ := fun j ↦ J (frameVector R j)
  let B := P037MetricGluing.realProductForm g
  have hStandard : (∑ j : Fin 4, (R.symm v) j • unit j) = R.symm v := by
    simpa only [unit, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr (R.symm v)
  have hFrame : (∑ j, a j • frameVector R j) = v := by
    simpa only [map_sum, map_smul, frameVector, R.apply_symm_apply] using congrArg R hStandard
  have hSum : (∑ j, a j • w j) = (0, 1) := by
    simpa only [map_sum, map_smul, w, hv] using congrArg J hFrame
  have hEntry (j i : Fin 4) : B (w j) (w i) = if j = i then 1 else 0 := h j i
  have hCoeff (i : Fin 4) : a i = d i := by
    calc
      a i = ∑ j, a j * B (w j) (w i) := by
        symm
        rw [Finset.sum_eq_single i]
        · rw [hEntry i i, if_pos rfl, mul_one]
        · intro j _ hji
          rw [hEntry j i, if_neg hji, mul_zero]
        · simp
      _ = B (∑ j, a j • w j) (w i) := by
        simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply,
          ContinuousLinearMap.smul_apply, smul_eq_mul]
      _ = d i := by
        rw [hSum]
        change P037MetricGluing.realProductForm g ((0 : V), (1 : ℝ)) (w i) = d i
        simp [P037MetricGluing.realProductForm_apply, w, d]
  have hAxis : J (∑ j, d j • frameVector R j) = (0, 1) := by
    have he : J (∑ j, a j • frameVector R j) = (0, 1) := (congrArg J hFrame).trans hv
    simpa only [hCoeff] using he
  refine ⟨?_, hAxis⟩
  let s : Plane →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ V ℝ).comp J
  calc
    (∑ j, d j ^ 2) = s (∑ j, d j • frameVector R j) := by
      simp only [map_sum, map_smul, pow_two, smul_eq_mul] <;> rfl
    _ = 1 := by
      change (J (∑ j, d j • frameVector R j)).2 = 1
      rw [hAxis]

#print axioms axis_expansion

end Knot036.Tail
end
