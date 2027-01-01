import P040DG05LiteralCap
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
open Set Function CategoryTheory DifferentialGeometry.Topology Convexity
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261109
open KnotHolonomy.ContractRevision20261110.SourceOriginalRationalAWCap001
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBoundary
open scoped BigOperators Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG05
open PD04 DG01 DG01.RationalCap

theorem AD08_original_cube_literal : AD08.OriginalCube.chain =
    ((qSubsetπ ({(0:V 4)}ᶜ : Set (V 4))).f 4).hom (cubeQ 4) := by
  rw [AD08.OriginalCube.chain_original]
  change ((SourceOriginalRelativeRational001.originalRelativeRationalChainMap
      ({(0:V 4)}ᶜ : Set (V 4))).f 4).hom
      (((integralRelativeChainSequence ({(0:V 4)}ᶜ : Set (V 4))).g.f 4).hom
        (cubeChain 4 originalAmbientCubeSimplex)) = _
  have h := ConcreteCategory.congr_hom
    (congrArg (fun f => f.f 4)
      (SourceOriginalRelativeRational001.originalRelativeRationalChainMap_π
        ({(0:V 4)}ᶜ : Set (V 4)))) (cubeChain 4 originalAmbientCubeSimplex)
  change ((SourceOriginalRelativeRational001.originalRelativeRationalChainMap
      ({(0:V 4)}ᶜ : Set (V 4))).f 4).hom
      (((integralRelativeChainSequence ({(0:V 4)}ᶜ : Set (V 4))).g.f 4).hom
        (cubeChain 4 originalAmbientCubeSimplex)) =
    ((qSubsetπ ({(0:V 4)}ᶜ : Set (V 4))).f 4).hom
      (originalQChain 4 (cubeChain 4 originalAmbientCubeSimplex)) at h
  refine h.trans ?_
  apply congrArg (((qSubsetπ ({(0:V 4)}ᶜ : Set (V 4))).f 4).hom)
  rw [PD01Reentry1011.original_coefficient]
  have e : originalAmbientCubeSimplex = fun π => vertexMap (cubeVertex 4 π) := by
    funext π
    apply ContinuousMap.ext
    intro t
    rfl
  rw [e]
  rfl

/-- The scalar is the existing AD08 value on its original positive cube.
No new normalization premise is introduced. -/
theorem AD08_normal_coefficient_one :
    scalarCochain 4 (AD08.normalizedCochain AD08.retainedCocycle) (cubeQ 4) = 1 := by
  change ((AD08.normalizedCochain AD08.retainedCocycle).hom
    (((qSubsetπ ({(0:V 4)}ᶜ : Set (V 4))).f 4).hom (cubeQ 4))).down = 1
  rw [← AD08_original_cube_literal,AD08.actual_cube_value]

/-- The actual AD08 normalized normal cocycle caps the original positive
eight-cube to exactly the positive base four-cube under the original AW cap. -/
theorem AD08_actual_cap44_cube :
    ((qPush (TopCat.ofHom (blockProj44 true))).f 4).hom
      ((rationalAWChains (TopCat.of (V 8)) 4 4
        (normalCochain44 (AD08.normalizedCochain AD08.retainedCocycle))).hom (cubeQ 8)) =
    cubeQ 4 := by
  rw [original_cap44_cube,AD08_normal_coefficient_one,one_smul]

#print axioms AD08_original_cube_literal
#print axioms AD08_normal_coefficient_one
#print axioms AD08_actual_cap44_cube
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG05
