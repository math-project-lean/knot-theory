import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06ModelWallConnectingClass
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04 DG01 DG01.RationalCap
theorem wallAvoidsCenter : MapsTo (ContinuousMap.id (V 4)) wall {(0:V 4)}ᶜ := by
  rintro a ⟨i,h|h⟩ eq <;> change a = 0 at eq <;> subst a <;> norm_num at h
def wallToLocal := integralRelativeChainMap (ContinuousMap.id (V 4)) wallAvoidsCenter
theorem wallToLocal_cubeChain :
    (wallToLocal.f 4).hom (((integralRelativeChainSequence wall).g.f 4).hom fourActual) = literalFourCycle.val := by
  rw [literalFourCycle_chain]
  have hh := ConcreteCategory.congr_hom (congrArg (fun f => HomologicalComplex.Hom.f f 4) (original_integral_π_nat (ContinuousMap.id (V 4)) wallAvoidsCenter)) fourActual
  rw [integralSingularChainMap_id,Category.id_comp] at hh
  exact hh
theorem wallCube_is_literalPositive : (HomologicalComplex.homologyMap wallToLocal 4).hom wallCubeClass = literalFourClass := by
  let C := integralRelativeChains ({(0:V 4)}ᶜ)
  have cyc : (HomologicalComplex.cyclesMap wallToLocal 4).hom wallCubeCycle = (C.sc 4).moduleCatCyclesIso.inv.hom literalFourCycle := by
    apply (ModuleCat.mono_iff_injective (C.iCycles 4)).mp inferInstance
    have h := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i wallToLocal 4) wallCubeCycle
    change _ = (wallToLocal.f 4).hom (((integralRelativeChains wall).iCycles 4).hom wallCubeCycle) at h
    rw [show ((integralRelativeChains wall).iCycles 4).hom wallCubeCycle = _ from intCycleMorphism_value _ _ _ _,wallToLocal_cubeChain] at h
    refine h.trans ?_
    exact (ConcreteCategory.congr_hom (C.sc 4).moduleCatCyclesIso_inv_iCycles literalFourCycle).symm
  have hh := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality wallToLocal 4) wallCubeCycle
  change (HomologicalComplex.homologyMap wallToLocal 4).hom wallCubeClass = (C.homologyπ 4).hom ((HomologicalComplex.cyclesMap wallToLocal 4).hom wallCubeCycle) at hh
  rw [cyc] at hh
  exact hh
#print axioms wallCube_is_literalPositive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
