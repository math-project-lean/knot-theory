import KnotHolonomy.ContractRevision20261029.ActualAxisWeakCurlRestriction
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The coefficientwise axis identity assembles into the actual
adjoint-valued weak identity. Compact test integrability is proved from
the derived continuous representatives; it is not a new assumption. -/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory
open scoped Topology ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualAxisWeakCurlVector

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions ASDAdjoint
open KnotHolonomy.ContractRevision20261029.ActualConnectionCoverContinuousTensor
open KnotHolonomy.ContractRevision20261029.ActualConnectionWeakCurl
open KnotHolonomy.ContractRevision20261029.ActualAxisWeakCurlRestriction

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)

def actualAxisCurlResidual
    (s : Completion.Surface d)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (i j : Fin 2) (φ : Model 2 → ℝ) (x : Model 2) : AdjointModel :=
  φ x • actualConnectionContinuousCurlVector S hS s u (Fin.castAdd 2 i) (Fin.castAdd 2 j)
      (axisCoordinates x) +
    fderiv ℝ φ x (EuclideanSpace.basisFun (Fin 2) ℝ i) •
      actualConnectionCoverContinuousTensor S hS s u.val (axisCoordinates x)
        (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ (Fin.castAdd 2 j)) -
    fderiv ℝ φ x (EuclideanSpace.basisFun (Fin 2) ℝ j) •
      actualConnectionCoverContinuousTensor S hS s u.val (axisCoordinates x)
        (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ (Fin.castAdd 2 i))

theorem actualAxisCurlResidual_integrable
    (s : Completion.Surface d)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (i j : Fin 2) (φ : Model 2 → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hcompact : HasCompactSupport φ)
    (hsub : ∀ x ∈ tsupport φ,
      axisCoordinates x ∈ uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    Integrable (actualAxisCurlResidual S hS s u i j φ) := by
  have haxis : Continuous axisCoordinates := by unfold axisCoordinates; fun_prop
  have hC := (actualConnectionContinuousCurlVector_continuousOn S hS s u
    (Fin.castAdd 2 i) (Fin.castAdd 2 j)).comp haxis.continuousOn hsub
  have hA := (actualConnectionCoverContinuousTensor_continuousOn S hS s u.val).comp
    haxis.continuousOn hsub
  have hD (i : Fin 2) : Continuous
      (fun x => fderiv ℝ φ x (EuclideanSpace.basisFun (Fin 2) ℝ i)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hR : ContinuousOn (actualAxisCurlResidual S hS s u i j φ) (tsupport φ) :=
    ((hφ.continuous.continuousOn.smul hC).add
      ((hD i).continuousOn.smul (hA.eval_const (fun _ =>
        EuclideanSpace.basisFun (Fin 4) ℝ (Fin.castAdd 2 j))))).sub
      ((hD j).continuousOn.smul (hA.eval_const (fun _ =>
        EuclideanSpace.basisFun (Fin 4) ℝ (Fin.castAdd 2 i))))
  apply (hR.integrableOn_compact hcompact.isCompact).integrable_of_forall_notMem_eq_zero
  intro x hx
  simp [actualAxisCurlResidual, image_eq_zero_of_notMem_tsupport hx,
    fderiv_of_notMem_tsupport (𝕜 := ℝ) hx]

theorem actualAxisCurlResidual_integral_zero
    (s : Completion.Surface d)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (i j : Fin 2) (φ : Model 2 → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hcompact : HasCompactSupport φ)
    (hsub : ∀ x ∈ tsupport φ,
      axisCoordinates x ∈ uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    (∫ x, actualAxisCurlResidual S hS s u i j φ x) = 0 := by
  let b := KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
  have hR := actualAxisCurlResidual_integrable S hS s u i j φ hφ hcompact hsub
  apply b.repr.injective
  ext out
  simp only [map_zero, Finsupp.zero_apply]
  change (b.coord out).toContinuousLinearMap
    (∫ x, actualAxisCurlResidual S hS s u i j φ x) = 0
  rw [← ContinuousLinearMap.integral_comp_comm _ hR]
  have h := actualAxisContinuousCurl_test_identity S hS s u i j out φ hφ hcompact hsub
  convert h using 1
  apply integral_congr_ae
  filter_upwards with x
  simp only [actualAxisCurlResidual, map_add, map_sub, map_smul, smul_eq_mul]
  change φ x * actualConnectionContinuousCurl S hS s u (Fin.castAdd 2 i)
      (Fin.castAdd 2 j) out (axisCoordinates x) +
      fderiv ℝ φ x (EuclideanSpace.basisFun (Fin 2) ℝ i) *
        b.repr (actualConnectionCoverContinuousTensor S hS s u.val (axisCoordinates x)
          (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ (Fin.castAdd 2 j))) out -
      fderiv ℝ φ x (EuclideanSpace.basisFun (Fin 2) ℝ j) *
        b.repr (actualConnectionCoverContinuousTensor S hS s u.val (axisCoordinates x)
          (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ (Fin.castAdd 2 i))) out = _
  rw [actualConnectionCoverContinuousTensor_coefficient,
    actualConnectionCoverContinuousTensor_coefficient]
  ring

/-- Any genuine linear scalar projection, in particular the original
first diagonal imaginary part, commutes with the actual weak axis curl. -/
theorem actualAxisCurlResidual_linear_test
    (s : Completion.Surface d)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (i j : Fin 2) (L : AdjointModel →L[ℝ] ℝ)
    (φ : Model 2 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcompact : HasCompactSupport φ)
    (hsub : ∀ x ∈ tsupport φ,
      axisCoordinates x ∈ uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    (∫ x, L (actualAxisCurlResidual S hS s u i j φ x)) = 0 := by
  rw [L.integral_comp_comm (actualAxisCurlResidual_integrable S hS s u i j φ hφ hcompact hsub),
    actualAxisCurlResidual_integral_zero S hS s u i j φ hφ hcompact hsub, map_zero]

#print axioms actualAxisCurlResidual_integrable
#print axioms actualAxisCurlResidual_integral_zero
#print axioms actualAxisCurlResidual_linear_test

end KnotHolonomy.ContractRevision20261029.ActualAxisWeakCurlVector
end
