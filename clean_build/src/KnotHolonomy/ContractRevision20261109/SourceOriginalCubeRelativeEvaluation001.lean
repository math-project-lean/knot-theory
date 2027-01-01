import KnotHolonomy.ContractRevision20261109.SourceOriginalCubeMayerEvaluation001

/-! Evaluate the pair and coordinate-cover Mayer boundaries on the literal
original signed24 cube class. The old integer quotient cycle is compared
through its actual coefficient map; no new generator is substituted. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory AlgebraicTopology
namespace KnotHolonomy.ContractRevision20261109.SourceOriginalCubeRelativeEvaluation001
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.SingularLoopNaturality DifferentialGeometry.Topology
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBoundary
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass
open SourceCapSmallConePair SourceOriginalCubeFourClass001
open SourceOriginalCubePunctureChains001 SourceOriginalCubeMayerEvaluation001
open SourceRationalRelativeFour001 SourceRationalMayerVietorisThree001
open SourceIntegerRationalChain001 SourceRationalChainElement001 SourceIntegralChainQInterface001
open SourceOriginalRelativeRational001 SourceIntegerRationalComplexCycles001

abbrev originalCubeChainZ := cubeChain 4 originalAmbientCubeSimplex

def originalCubeChainQ : rationalCoefficient ⟶ (chainComplexQ E4).X 4 :=
  integralElementQ 4 originalCubeChainZ

theorem originalCubeChainQ_boundary :
    originalCubeChainQ ≫ (chainComplexQ E4).d 4 3=
      originalCubePunctureCycleQ ≫ (chainComplexQ OriginalPuncture).iCycles 3 ≫
        (pairSubspaceChainMap ambientFourPuncturedPair).f 3 := by
  rw [←Category.assoc,originalCubePunctureCycleQ_i]
  change integralElementQ 4 originalCubeChainZ ≫ (chainComplexQ E4).d 4 3=
    integralElementQ 3 originalCubePunctureBoundary ≫
      (chainMap (singularSubspaceInclusion originalPunctureSet)).f 3
  rw [integralElementQ_boundary,integralElementQ_naturality,
    originalCubePunctureBoundary_inclusion]

def originalCubeCategoricalCycleZ : (integralRelativeChains originalPunctureSet).cycles 4 :=
  ((integralRelativeChains originalPunctureSet).sc 4).moduleCatCyclesIso.inv
    actualOriginalCubeFourRelativeCycle

theorem originalCubeCategoricalCycleZ_i :
    (integralRelativeChains originalPunctureSet).iCycles 4 originalCubeCategoricalCycleZ=
      (integralRelativeChainSequence originalPunctureSet).g.f 4 originalCubeChainZ := by
  change (((integralRelativeChains originalPunctureSet).sc 4).moduleCatCyclesIso.inv ≫
    ((integralRelativeChains originalPunctureSet).sc 4).iCycles)
      actualOriginalCubeFourRelativeCycle=_
  rw [ShortComplex.moduleCatCyclesIso_inv_iCycles]
  rfl

def originalCubeCoefficientCycleQ :
    (ambientFourPuncturedPair.singularChainComplex rationalCoefficient).cycles 4 :=
  coefficientComplexCycles (originalRelativeRationalChainMap originalPunctureSet) 4
    originalCubeCategoricalCycleZ

theorem originalCubeCoefficientCycleQ_i :
    (ambientFourPuncturedPair.singularChainComplex rationalCoefficient).iCycles 4
      originalCubeCoefficientCycleQ=
    (ambientFourPuncturedPair.singularChainComplexπ rationalCoefficient).f 4
      (integerRationalDegree (TopCat.toSSet.obj (TopCat.of E4)) 4 originalCubeChainZ) := by
  rw [originalCubeCoefficientCycleQ,coefficientComplexCycles_i_apply,
    originalCubeCategoricalCycleZ_i]
  exact congrArg (fun f=>f.f 4 originalCubeChainZ)
    (originalRelativeRationalChainMap_π originalPunctureSet)

theorem originalCubeRelativeFourCycle_original :
    relativeFourCycle ambientFourPuncturedPair originalCubeChainQ
      originalCubePunctureCycleQ originalCubeChainQ_boundary (ULift.up (1:ℚ))=
        originalCubeCoefficientCycleQ := by
  apply (ModuleCat.mono_iff_injective
    ((ambientFourPuncturedPair.singularChainComplex rationalCoefficient).iCycles 4)).mp
      inferInstance
  rw [originalCubeCoefficientCycleQ_i]
  have h:=congrArg (fun f=>f (ULift.up (1:ℚ)))
    (relativeFourCycle_iCycles ambientFourPuncturedPair originalCubeChainQ
      originalCubePunctureCycleQ originalCubeChainQ_boundary)
  change (ambientFourPuncturedPair.singularChainComplex rationalCoefficient).iCycles 4
    (relativeFourCycle ambientFourPuncturedPair originalCubeChainQ
      originalCubePunctureCycleQ originalCubeChainQ_boundary (ULift.up (1:ℚ))) =
    (ambientFourPuncturedPair.singularChainComplexπ rationalCoefficient).f 4
    (originalCubeChainQ (ULift.up (1:ℚ))) at h
  have hq : originalCubeChainQ (ULift.up (1:ℚ))=
      integerRationalDegree (TopCat.toSSet.obj (TopCat.of E4)) 4 originalCubeChainZ :=
    rationalElement_one _
  rw [hq] at h
  exact h

theorem originalCubeRelativeFourClass_original :
    relativeFourClass ambientFourPuncturedPair originalCubeChainQ
      originalCubePunctureCycleQ originalCubeChainQ_boundary (ULift.up (1:ℚ))=
        originalAmbientCubeFourClassQ := by
  change (ambientFourPuncturedPair.singularChainComplex rationalCoefficient).homologyπ 4
    (relativeFourCycle ambientFourPuncturedPair originalCubeChainQ
      originalCubePunctureCycleQ originalCubeChainQ_boundary (ULift.up (1:ℚ)))=_
  rw [originalCubeRelativeFourCycle_original,originalCubeCoefficientCycleQ,
    coefficientComplexCycles_π_apply]
  rfl

theorem originalAmbientCubeFourClassQ_pair_boundary :
    ambientFourPuncturedPair.singularHomologyδ rationalCoefficient 4 3 rfl
      originalAmbientCubeFourClassQ=
    (chainComplexQ OriginalPuncture).homologyπ 3
      (originalCubePunctureCycleQ (ULift.up (1:ℚ))) := by
  rw [←originalCubeRelativeFourClass_original]
  exact congrArg (fun f=>f (ULift.up (1:ℚ)))
    (relativeFourClass_boundary ambientFourPuncturedPair originalCubeChainQ
      originalCubePunctureCycleQ originalCubeChainQ_boundary)

theorem originalAmbientCubeFourClassQ_pair_Mayer :
    boundaryThree originalPuncturedU_isOpen originalPuncturedV_isOpen originalPuncturedUV_cover
      (ambientFourPuncturedPair.singularHomologyδ rationalCoefficient 4 3 rfl
        originalAmbientCubeFourClassQ)=
    -((chainComplexQ ↥(U∩V)).homologyπ 2
      (originalCubeUVPositiveCycleQ (ULift.up (1:ℚ)))) := by
  rw [originalAmbientCubeFourClassQ_pair_boundary]
  exact congrArg (fun f=>f (ULift.up (1:ℚ))) originalCubePunctureCycleQ_Mayer

#print axioms originalCubeRelativeFourClass_original
#print axioms originalAmbientCubeFourClassQ_pair_Mayer
end KnotHolonomy.ContractRevision20261109.SourceOriginalCubeRelativeEvaluation001
