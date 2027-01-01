import KnotHolonomy.ContractRevision20261109.SourceOriginalGaussCoefficient001

/-! Literal rational B-minus-A chain of the ORIGINAL two quotient clocks.
The integral coefficient map sends the original cycle to this exact chain.
Its actual Gauss pushforward has the original integer coordinate, now in Q. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261109.SourceOriginalRationalTorus001
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Handoff20261011.IntegralTorusGaussCycle
open KnotHolonomy.Handoff20261011.TargetLinkingGaussMap (Torus Sphere2)
open KnotHolonomy.ProofContracts20261013.Classical (gaussCoordinate)
open SourceIntegerRationalChain001 SourceIntegerRationalHomology001
open SourceSphereMembraneCycle001 SourceOriginalGaussCoefficient001

def originalTorus2ChainQ : rationalCoefficient ⟶ (chainComplexQ Torus).X 2 :=
  (singularSet Torus).ιChainComplex torusSimplexB-
    (singularSet Torus).ιChainComplex torusSimplexA

theorem originalTorus2ChainQ_boundary : originalTorus2ChainQ ≫ (chainComplexQ Torus).d 2 1=0 := by
  rw [originalTorus2ChainQ,Preadditive.sub_comp,SSet.ιChainComplex_d,SSet.ιChainComplex_d]
  simp [Fin.sum_univ_succ,torusSimplexB_face_zero,torusSimplexB_face_one,
    torusSimplexB_face_two,sub_eq_add_neg]
  abel

def originalTorus2CycleQ : rationalCoefficient ⟶ (chainComplexQ Torus).cycles 2 :=
  (chainComplexQ Torus).liftCycles originalTorus2ChainQ 1 (by simp) originalTorus2ChainQ_boundary

theorem originalTorus2CycleQ_iCycles :
    originalTorus2CycleQ ≫ (chainComplexQ Torus).iCycles 2=originalTorus2ChainQ := by
  simp [originalTorus2CycleQ]

def originalTorus2ClassMapQ : rationalCoefficient ⟶ (chainComplexQ Torus).homology 2 :=
  originalTorus2CycleQ ≫ (chainComplexQ Torus).homologyπ 2

def originalTorus2ClassQ : (chainComplexQ Torus).homology 2 :=
  originalTorus2ClassMapQ (ULift.up (1:ℚ))

theorem originalTorus2Chain_coefficient :
    torus2ChainZ ≫ (integerRationalChainMap (singularSet Torus)).f 2=
      coefficientInclusion ≫ rationalRestriction.map originalTorus2ChainQ := by
  rw [integerRationalChainMap_f,torus2ChainZ,Preadditive.sub_comp,
    ι_integerRationalDegree,ι_integerRationalDegree,originalTorus2ChainQ,
    Functor.map_sub,Preadditive.comp_sub]

theorem originalTorus2ClassMap_coefficient :
    torus2ClassMapZ ≫ integerRationalHomologyMap (singularSet Torus) 2=
      coefficientInclusion ≫ rationalRestriction.map originalTorus2ClassMapQ := by
  change torus2CycleZ ≫ (chainComplexZ Torus).homologyπ 2 ≫
    integerRationalHomologyMap (singularSet Torus) 2=
      coefficientInclusion ≫ rationalRestriction.map
        (originalTorus2CycleQ ≫ (chainComplexQ Torus).homologyπ 2)
  apply integerRationalHomologyMap_cycle
  rw [←Category.assoc,torus2CycleZ_iCycles,←rationalRestriction.map_comp,
    originalTorus2CycleQ_iCycles]
  exact originalTorus2Chain_coefficient

theorem originalTorus2Class_coefficient :
    integerRationalHomologyMap (singularSet Torus) 2 torus2ClassZ=originalTorus2ClassQ :=
  congrArg (fun f:integerCoefficient ⟶
      rationalRestriction.obj ((chainComplexQ Torus).homology 2)=>f (ULift.up (1:ℤ)))
    originalTorus2ClassMap_coefficient

theorem originalGauss_literal_rational_pushforward (G : C(Torus,Sphere2)) :
    SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom G)) rationalCoefficient 2
      originalTorus2ClassQ=
      (gaussCoordinate G:ℚ) • sphereMembraneClass (ULift.up (1:ℚ)) := by
  rw [←originalTorus2Class_coefficient]
  exact originalGauss_coefficient_pushforward G

#print axioms originalGauss_literal_rational_pushforward
end KnotHolonomy.ContractRevision20261109.SourceOriginalRationalTorus001
