import KnotHolonomy.ContractRevision20261029.ActualReferenceCurvatureOffAngularSupport
import KnotHolonomy.ContractRevision20261027.NativeActualNormalEulerThomStage05Bundle
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import KnotHolonomy.ContractRevision20261027.NativeActualArbitraryPoincarePairingBundle
import KnotHolonomy.ContractRevision20261029.ActualAmbientReducedCurvatureTrace

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function MeasureTheory
open scoped Topology BigOperators ContDiff
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261025.NativeNormalDiskThom

namespace KnotHolonomy.ContractRevision20261029.ActualNormalCoordinateVolume

def normalCoordinateSplitIsometry : Model 4 ≃ₗᵢ[ℝ] WithLp 2 (Model 2 × Model 2) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm).trans
      (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin 2 ⊕ Fin 2 => ℝ))

def normalCoordinateSplit : Model 4 ≃ᵐ Model 2 × Model 2 :=
  normalCoordinateSplitIsometry.toMeasurableEquiv.trans
    (MeasurableEquiv.toLp 2 (Model 2 × Model 2)).symm

/-- The split is literally the existing baseCoordinates and normalProjection. -/
theorem normalCoordinateSplit_apply (z : Model 4) :
    normalCoordinateSplit z = (baseCoordinates z, normalProjection z) := by
  ext j <;> fin_cases j <;>
    simp [normalCoordinateSplit, normalCoordinateSplitIsometry,
      LinearIsometryEquiv.piLpCongrLeft, PiLp.sumPiLpEquivProdLpPiLp,
      baseCoordinates, normalProjection, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left] <;> rfl
end KnotHolonomy.ContractRevision20261029.ActualNormalCoordinateVolume
end
