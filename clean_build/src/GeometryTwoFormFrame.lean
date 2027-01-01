import GeometrySourceFrame
import KnotHolonomy.ContractRevision20261109.SourceOrientedHodgeModel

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
open KnotHolonomy.ContractRevision20261109.SourceActualEndHodgeTransport
open KnotHolonomy.ContractRevision20261109.SourceOrientedHodgeModel

section Algebra
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  (b : Module.Basis (Fin 4) ℝ E)

def twoFormCoefficientsLinearEquiv :
    (E [⋀^Fin 2]→L[ℝ] V) ≃ₗ[ℝ] (Fin 6 → V) where
  toFun T := actualTwoFormFrameCoefficient T b
  invFun c := formOfCoefficients b c
  left_inv T := formOfCoefficients_coefficients b T
  right_inv c := formOfCoefficients_readback b c
  map_add' := by intro T U; funext k; rfl
  map_smul' := by intro t T; funext k; rfl

variable [FiniteDimensional ℝ V]

def twoFormCoefficients : (E [⋀^Fin 2]→L[ℝ] V) ≃L[ℝ] (Fin 6 → V) := by
  letI : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] V) :=
    FiniteDimensional.of_injective (twoFormCoefficientsLinearEquiv (V:=V) b).toLinearMap
      (twoFormCoefficientsLinearEquiv (V:=V) b).injective
  exact (twoFormCoefficientsLinearEquiv (V:=V) b).toContinuousLinearEquiv

theorem twoFormCoefficients_apply (T : E [⋀^Fin 2]→L[ℝ] V) (k : Fin 6) :
    twoFormCoefficients b T k = actualTwoFormFrameCoefficient T b k := rfl

theorem twoFormCoefficients_inverse_apply (c : Fin 6 → V) :
    (twoFormCoefficients b).symm c = formOfCoefficients b c := rfl

end Algebra

section Field
variable {X E V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (U : Set X) (e : X → EuclideanSpace ℝ (Fin 4) ≃L[ℝ] E)
  (he : ContDiffOn ℝ ∞ (fun z => (e z).toContinuousLinearMap) U)

def twoFormFrameField (z : X) :
    (E [⋀^Fin 2]→L[ℝ] V) ≃L[ℝ] (Fin 6 → V) :=
  twoFormCoefficients ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map (e z).toLinearEquiv)

include he in
theorem twoFormFrameField_smooth :
    ContDiffOn ℝ ∞ (fun z => (twoFormFrameField (V:=V) e z).toContinuousLinearMap) U := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map (e (Classical.arbitrary X)).toLinearEquiv
  letI : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] V) :=
    FiniteDimensional.of_injective (twoFormCoefficientsLinearEquiv (V:=V) b).toLinearMap
      (twoFormCoefficientsLinearEquiv (V:=V) b).injective
  apply contDiffOn_clm_apply.mpr
  intro T
  apply contDiffOn_pi.mpr
  intro k
  have hpair : ContDiffOn ℝ ∞
      (fun z => ![(e z) (EuclideanSpace.basisFun (Fin 4) ℝ
          (KnotHolonomy.FullContracts20261013.ASDGeometry.pairFirst k)),
        (e z) (EuclideanSpace.basisFun (Fin 4) ℝ
          (KnotHolonomy.FullContracts20261013.ASDGeometry.pairSecond k))]) U := by
    apply contDiffOn_pi.mpr
    intro j
    fin_cases j <;> exact he.clm_apply contDiffOn_const
  exact T.toContinuousMultilinearMap.contDiff.comp_contDiffOn hpair

include he in
theorem twoFormFrameField_inverse_smooth :
    ContDiffOn ℝ ∞ (fun z => (twoFormFrameField (V:=V) e z).symm.toContinuousLinearMap) U := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map (e (Classical.arbitrary X)).toLinearEquiv
  letI : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] V) :=
    FiniteDimensional.of_injective (twoFormCoefficientsLinearEquiv (V:=V) b).toLinearMap
      (twoFormCoefficientsLinearEquiv (V:=V) b).injective
  intro z hz
  have h := (contDiffAt_map_inverse (twoFormFrameField (V:=V) e z)).comp_contDiffWithinAt z
    (twoFormFrameField_smooth (V:=V) U e he z hz)
  have hf : (ContinuousLinearMap.inverse ∘
      (fun y => (twoFormFrameField (V:=V) e y).toContinuousLinearMap)) =
      (fun y => (twoFormFrameField (V:=V) e y).symm.toContinuousLinearMap) := by
    funext y
    exact ContinuousLinearMap.inverse_equiv (twoFormFrameField (V:=V) e y)
  rw [hf] at h
  exact h

end Field
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
