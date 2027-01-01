import KnotHolonomy.ContractRevision20261109.SourceOriginalCubeModelClass001

/-! The unchanged signed original cube, transported on actual cycles by the
published integer-to-rational chain map.  No homology preimage is selected. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000
set_option maxHeartbeats 1800000

open CategoryTheory HomologicalComplex

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD08.OriginalCube

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass
open KnotHolonomy.ContractRevision20261109
open SourceCapSmallConePair SourceOriginalCubeFourClass001
open SourceOriginalRelativeRational001 SourceIntegerRationalComplexCycles001
open DifferentialGeometry.Topology

abbrev C := ambientFourPuncturedPair.singularChainComplex rationalCoefficient
abbrev integralC := integralRelativeChains ({0}ᶜ : Set E4)

/-- The original concrete kernel cycle, inserted through the same canonical
kernel-to-cycles isomorphism used by its original `moduleHomologyClass`. -/
def integralCycle : integralC.cycles 4 :=
  (integralC.sc 4).moduleCatCyclesIso.inv actualOriginalCubeFourRelativeCycle

theorem integralCycle_underlying :
    integralC.iCycles 4 integralCycle = actualOriginalCubeFourRelativeCycle.val := by
  exact (integralC.sc 4).moduleCatCyclesIso_inv_iCycles_apply
    actualOriginalCubeFourRelativeCycle

/-- The original relative integral cycle, transported by the already verified
coefficient chain map and its actual restriction-of-scalars cycles comparison. -/
def cycle : C.cycles 4 :=
  coefficientComplexCycles (originalRelativeRationalChainMap ({0}ᶜ : Set E4)) 4
    integralCycle

/-- An actual element of the original relative degree-four chain object. -/
def chain : C.X 4 := C.iCycles 4 cycle

/-- The same original g4 class, with the original positive cube sign. -/
theorem class_eq : C.homologyπ 4 cycle = originalAmbientCubeFourClassQ := by
  exact coefficientComplexCycles_π_apply
    (originalRelativeRationalChainMap ({0}ᶜ : Set E4)) 4
    integralCycle

/-- The chain is exactly the coefficient chain-map image of the original
integer relative cube chain, not a newly chosen representative. -/
theorem chain_original :
    chain =
      (originalRelativeRationalChainMap ({0}ᶜ : Set E4)).f 4
        actualOriginalCubeFourRelativeCycle.val := by
  have h := coefficientComplexCycles_i_apply
    (originalRelativeRationalChainMap ({0}ᶜ : Set E4)) 4
    integralCycle
  change chain = (originalRelativeRationalChainMap ({0}ᶜ : Set E4)).f 4
    (integralC.iCycles 4 integralCycle) at h
  rwa [integralCycle_underlying] at h

theorem boundary : C.d 4 3 chain = 0 := by
  exact congrArg (fun f : C.cycles 4 ⟶ C.X 3 => f cycle) (C.iCycles_d 4 3)

#print axioms cycle
#print axioms class_eq
#print axioms chain_original
#print axioms boundary

end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD08.OriginalCube
