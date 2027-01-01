import P040SigmaLocalCubeClasses
import P040DG11CubeCoefficient

/-! Exact integral-to-rational readback of the distinct two-cube and
the four-cube used by the actual Sigma two-plus-two cap. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 8000
open Set CategoryTheory DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261026
  NativeActualSourceLocalSquare NativeActualOriginalCubeChainTransport
  NativeActualRelativeTwoChainRepresentatives
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040SigmaModel
open DG01 DG01.RationalCap PD04 P040DG05

theorem originalPlaneCube_is_literal :
    originalPlaneCubeSimplex 0 1 = fun π => vertexMap (cubeVertex 2 π) := by
  funext π
  apply ContinuousMap.ext
  intro t
  simp [originalPlaneCubeSimplex]
  rfl

theorem literalPlane_rational_model :
    (integerToRationalRelativeH ({(0:V 2)}ᶜ) 2).hom literalPlaneTwo = modelTwoCubeClass := by
  rw [literalPlaneTwo,originalRelativeTwoClass,P040DG11.integerToRational_cycle_class]
  apply congrArg ((punctureQ 2).homologyπ 2).hom
  apply (punctureQ 2).moduleCat_iCycles_injective 2
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk]
  have h := P040DG11.rationalizedLiteralCycle_chain ({(0:V 2)}ᶜ) 2
    (originalRelativeTwoCycle ({(0:V 2)}ᶜ) (cubeChain 2 (originalPlaneCubeSimplex 0 1))
      (originalPlaneCubeChain_boundary_supported 0 1 (by norm_num)))
    (cubeChain 2 (originalPlaneCubeSimplex 0 1)) rfl
  apply h.trans
  exact congrArg (fun f => ((qSubsetπ ({(0:V 2)}ᶜ)).f 2).hom
    (fromIntegerBasis 2 (cubeChain 2 f))) originalPlaneCube_is_literal

def modelFullToPuncture4 : modelFullChain ⟶ punctureQ 4 :=
  eqToHom (congrArg (fun A : Set (V 4) => (qSubsetPair A).chainComplex coeff) model_offBlock_union)

theorem modelFullToPuncture4_π :
    modelFullPair.chainComplexπ coeff ≫ modelFullToPuncture4 =
      qSubsetπ ({(0:V 4)}ᶜ : Set (V 4)) := by
  have aux {A B : Set (V 4)} (h : A = B) :
      qSubsetπ A ≫ eqToHom (congrArg (fun U : Set (V 4) => (qSubsetPair U).chainComplex coeff) h) =
        qSubsetπ B := by subst B; simp
  exact aux model_offBlock_union

theorem literalFour_rational_model :
    (HomologicalComplex.homologyMap modelFullToPuncture4 4).hom modelPublicCubeClass4 =
      (integerToRationalRelativeH ({(0:V 4)}ᶜ) 4).hom literalFourClass := by
  rw [modelPublicCubeClass4_readback]
  erw [HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk]
  rw [literalFourClass,P040DG11.integerToRational_cycle_class]
  apply congrArg ((punctureQ 4).homologyπ 4).hom
  apply (punctureQ 4).moduleCat_iCycles_injective 4
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk]
  have h := ConcreteCategory.congr_hom (congrArg (fun f => f.f 4) modelFullToPuncture4_π) (cubeQ 4)
  exact h.trans (P040DG11.rationalizedLiteralCycle_chain ({(0:V 4)}ᶜ) 4 literalFourCycle
    (cubeChain 4 fourOriginal) literalFourCycle_chain).symm

#print axioms literalPlane_rational_model
#print axioms literalFour_rational_model
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040SigmaModel
