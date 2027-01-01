import KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
import KnotHolonomy.ContractRevision20261020.NativeUniformCommutatorBound

/-! The retained literal su(2) bracket estimate, transferred through the
proved exact matrix dictionary to the original endomorphism fibers. -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ContractRevision20261020.NativeSharpCommutatorBound
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SingularAnalysis
open NativeWeakCurvatureConstruction NativeAdjointChartIsometry
open NativeAdjointModelIdentification NativeUniformCommutatorBound

attribute [local instance] LieRing.ofAssociativeRing
local instance : Module ℝ su2 := (inferInstance : NormedSpace ℝ su2).toModule

theorem modelMatrix_actualCommutator (A B : AdjointModel) :
    modelMatrix (actualCommutator SU2Model A B) =
      modelMatrix A * modelMatrix B - modelMatrix B * modelMatrix A := by
  simp only [modelMatrix_eq_operatorMatrix, operatorMatrix]
  change LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
      ((AdjointFiber.toEnd SU2Model A).toLinearMap.comp (AdjointFiber.toEnd SU2Model B).toLinearMap -
        (AdjointFiber.toEnd SU2Model B).toLinearMap.comp (AdjointFiber.toEnd SU2Model A).toLinearMap) = _
  rw [map_sub,
    LinearMap.toMatrix_comp (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis,
    LinearMap.toMatrix_comp (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis]

theorem nativeHilbert_commutator (A B : AdjointModel) :
    nativeHilbertEquiv (actualCommutator SU2Model A B) =
      SU2HilbertTrace.adjoint (SU2HilbertTrace.toActual (nativeHilbertEquiv A))
        (nativeHilbertEquiv B) := by
  apply SU2HilbertTrace.toActual.injective
  apply Subtype.ext
  change SU2HilbertTrace.toMatrix (nativeHilbertEquiv (actualCommutator SU2Model A B)) =
    SU2HilbertTrace.toMatrix
      (SU2HilbertTrace.adjoint (SU2HilbertTrace.toActual (nativeHilbertEquiv A))
        (nativeHilbertEquiv B))
  rw [toMatrix_nativeHilbertEquiv, SU2HilbertTrace.toMatrix_adjoint,
    SU2HilbertTrace.toActual_coe, toMatrix_nativeHilbertEquiv,
    toMatrix_nativeHilbertEquiv, modelMatrix_actualCommutator]

theorem norm_actualCommutator_model_le_two (A B : AdjointModel) :
    ‖actualCommutator SU2Model A B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  have h := SU2HilbertTrace.norm_adjoint_apply_le (nativeHilbertEquiv A) (nativeHilbertEquiv B)
  rw [← nativeHilbert_commutator, nativeHilbertEquiv_norm,
    nativeHilbertEquiv_norm, nativeHilbertEquiv_norm] at h
  exact h

theorem modelCommutatorBound_le_two : modelCommutatorBound ≤ 2 := by
  change ‖commutatorContinuous SU2Model‖ ≤ 2
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro A
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro B
  exact norm_actualCommutator_model_le_two A B

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)

include J in
theorem norm_actualCommutator_fiber_le_two (q : ASDGeometry.Complement G)
    (A B : Fiber E q) :
    ‖actualCommutator (E.Fiber q) A B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  apply (norm_actualCommutator_fiber_le E J q A B).trans
  gcongr
  exact modelCommutatorBound_le_two

include J in
theorem actualWeakCurvature_norm_bound_two
    (a : ASDAdjoint.CovariantTensor E 1) (da : ASDAdjoint.CovariantTensor E 2)
    (Fref : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (X Y : TangentSpace (𝓡 4) q),
    ‖actualWeakCurvature E a da Fref q ![X, Y]‖ ≤
      ‖Fref q ![X, Y]‖ + ‖da q ![X, Y]‖ + ‖da q ![Y, X]‖ +
        2 * ‖a q ![X]‖ * ‖a q ![Y]‖ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro X Y
  apply (actualWeakCurvature_norm_bound E J a da Fref q X Y).trans
  gcongr
  exact modelCommutatorBound_le_two

#print axioms nativeHilbert_commutator
#print axioms norm_actualCommutator_fiber_le_two
#print axioms actualWeakCurvature_norm_bound_two

end KnotHolonomy.ContractRevision20261020.NativeSharpCommutatorBound
