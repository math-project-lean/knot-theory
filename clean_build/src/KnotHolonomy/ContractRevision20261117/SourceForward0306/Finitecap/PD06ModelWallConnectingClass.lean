import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06LocalWallThreeCube
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04
local notation "S" => integralRelativeChainSequence wall
abbrev fourActual := cubeChain 4 fourOriginal
theorem wallCycleClosed : (((S).X₁).d 3 2).hom orientedWallChain = 0 := by
  let inc := (S).f
  have hh := ConcreteCategory.congr_hom (inc.comm 3 2) orientedWallChain
  change ((integralSingularChains _).d 3 2).hom (((integralSingularChainMap (singularSubspaceInclusion wall)).f 3).hom orientedWallChain) =
    (inc.f 2).hom (((S).X₁.d 3 2).hom orientedWallChain) at hh
  rw [orientedWallChain_literal] at hh
  have zz := ConcreteCategory.congr_hom ((integralSingularChains (V 4)).d_comp_d 4 3 2) fourActual
  haveI := (integralRelativeChainSequence_shortExact wall).mono_f
  haveI : Mono (inc.f 2) := inferInstance
  apply (ModuleCat.mono_iff_injective (inc.f 2)).mp inferInstance
  rw [map_zero,←hh];exact zz
theorem wallCubeRelativeClosed : ((S).X₃.d 4 3).hom (((S).g.f 4).hom fourActual) = 0 := by
  have h := ConcreteCategory.congr_hom ((S).g.comm 4 3) fourActual
  change ((S).X₃.d 4 3).hom (((S).g.f 4).hom fourActual) = ((S).g.f 3).hom (((integralSingularChains _).d 4 3).hom fourActual) at h
  rw [h,←orientedWallChain_literal]
  exact ConcreteCategory.congr_hom (congrArg (fun f => HomologicalComplex.Hom.f f 3) (S).zero) _
def intCycleMorphism (C : ChainComplex (ModuleCat ℤ) ℕ) (k : ℕ) (z : C.X (k+1)) (closed : (C.d (k+1) k).hom z = 0) :
    ModuleCat.of ℤ ℤ ⟶ C.cycles (k+1) :=
  C.liftCycles (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ z)) k (by simp) (by
    apply ModuleCat.hom_ext;apply LinearMap.ext;intro a
    simp [LinearMap.toSpanSingleton_apply,closed])
theorem intCycleMorphism_value (C : ChainComplex (ModuleCat ℤ) ℕ) (k : ℕ) (z : C.X (k+1)) (h : (C.d (k+1) k).hom z = 0) :
  (C.iCycles (k+1)).hom ((intCycleMorphism C k z h).hom 1) = z := by
  have hi : intCycleMorphism C k z h ≫ C.iCycles (k+1) = ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ z) := HomologicalComplex.liftCycles_i _ _ _ _ _
  have hh := ConcreteCategory.congr_hom hi (1:ℤ)
  exact hh.trans (by simp [LinearMap.toSpanSingleton_apply])
def wallCycle := (intCycleMorphism (S).X₁ 2 orientedWallChain wallCycleClosed).hom 1
def wallCubeCycle := (intCycleMorphism (S).X₃ 3 (((S).g.f 4).hom fourActual) wallCubeRelativeClosed).hom 1
def wallCubeClass := ((S).X₃.homologyπ 4).hom wallCubeCycle
def wallClass := ((S).X₁.homologyπ 3).hom wallCycle
theorem wallCube_connecting : ((integralRelativeChainSequence_shortExact wall).δ 4 3 rfl).hom wallCubeClass = wallClass := by
  exact (integralRelativeChainSequence_shortExact wall).moduleCat_δ_homologyπ 4 3 rfl wallCubeCycle fourActual
    (intCycleMorphism_value _ 3 _ _).symm wallCycle ((intCycleMorphism_value _ 2 _ _) ▸ orientedWallChain_literal)
#print axioms wallCube_connecting
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
