import KnotHolonomy.ContractRevision20261029.ScalarThreeFormPairing
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverMeasure

/-! Exact finite-coordinate integral of d(test) wedge a genuine three-form,
and Bochner integral transport through the actual many-sheet normal cover.
The latter uses its measure law and proved measurability, not injectivity. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory
open scoped Topology ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261029.NativeScalarThreeTestIntegral
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverMeasure
open KnotHolonomy.ContractRevision20261029.ScalarThreeFormPairing

theorem scalarThreeTest_integral
    (P : Model 4 → Model 4 [⋀^Fin 3]→L[ℝ] ℝ) (test : Model 4 → ℝ)
    (hP : ∀ i j k l : Fin 4, Integrable (fun z => P z
      ![EuclideanSpace.basisFun (Fin 4) ℝ i,EuclideanSpace.basisFun (Fin 4) ℝ j,
        EuclideanSpace.basisFun (Fin 4) ℝ k] *
      fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ l))) :
    let W := fun z => scalarThreeWedge (fderiv ℝ test z) (P z) (EuclideanSpace.basisFun (Fin 4) ℝ)
    let c := fun i j k l z => P z
      ![EuclideanSpace.basisFun (Fin 4) ℝ i,EuclideanSpace.basisFun (Fin 4) ℝ j,
        EuclideanSpace.basisFun (Fin 4) ℝ k] *
      fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ l)
    Integrable W ∧ (∫ z, W z) =
      (∫ z, c 1 2 3 0 z) - (∫ z, c 0 2 3 1 z) +
      (∫ z, c 0 1 3 2 z) - (∫ z, c 0 1 2 3 z) := by
  dsimp only
  let c := fun i j k l z => P z
    ![EuclideanSpace.basisFun (Fin 4) ℝ i,EuclideanSpace.basisFun (Fin 4) ℝ j,
      EuclideanSpace.basisFun (Fin 4) ℝ k] *
    fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ l)
  have he (z : Model 4) :
      scalarThreeWedge (fderiv ℝ test z) (P z) (EuclideanSpace.basisFun (Fin 4) ℝ) =
        c 1 2 3 0 z - c 0 2 3 1 z + c 0 1 3 2 z - c 0 1 2 3 z := by
    rw [scalarThreeWedge_apply]
    dsimp only [c]
    ring
  constructor
  · exact (((hP 1 2 3 0).sub (hP 0 2 3 1)).add (hP 0 1 3 2)).sub
      (hP 0 1 2 3) |>.congr (Filter.Eventually.of_forall (fun z => (he z).symm))
  · simp only [he]
    have hi (i j k l : Fin 4) : Integrable (c i j k l) := hP i j k l
    have hAB : Integrable (fun z => c 1 2 3 0 z - c 0 2 3 1 z) :=
      (hi 1 2 3 0).sub (hi 0 2 3 1)
    have hABC : Integrable (fun z => c 1 2 3 0 z - c 0 2 3 1 z + c 0 1 3 2 z) :=
      hAB.add (hi 0 1 3 2)
    rw [integral_sub hABC (hi 0 1 2 3), integral_add hAB (hi 0 1 3 2),
      integral_sub (hi 1 2 3 0) (hi 0 2 3 1)]

theorem actualNormalUniformizing_integral (nu : ℕ) (hnu : 0 < nu)
    (f : Model 4 → ℝ) (hf : AEStronglyMeasurable f volume) :
    (∫ z, f (normalUniformizingCoordinates nu z)) = ∫ z, f z := by
  have hp := actualNormalUniformizing_measurePreserving nu hnu
  have hm : AEStronglyMeasurable f (Measure.map (normalUniformizingCoordinates nu) volume) := by
    rwa [hp.map_eq]
  calc
    _ = ∫ z, f z ∂Measure.map (normalUniformizingCoordinates nu) volume :=
      (integral_map hp.measurable.aemeasurable hm).symm
    _ = _ := by rw [hp.map_eq]

#print axioms scalarThreeTest_integral
#print axioms actualNormalUniformizing_integral
end KnotHolonomy.ContractRevision20261029.NativeScalarThreeTestIntegral
