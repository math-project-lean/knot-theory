import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04EightCubeTrueSmallCycle
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04EightIntegerPairingHomology
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04EightIntegralLiteralSmallComparison
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
def smallToLiteralEquiv8 : ((small8.chainComplex CZ).homology 8) ≃ₗ[ℤ] integralLocalHomology 8 (0:V 8) := by
  letI := smallToLiteralEight_isIso 8
  exact (asIso (HomologicalComplex.homologyMap smallToLiteralEight 8)).toLinearEquiv
def literalEightCycle := moduleCycleMap ((HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 8).map smallToLiteralEight) small8CubeCycle
theorem literalEightCycle_chain : literalEightCycle.val = ((integralRelativeChainSequence ({(0:V 8)}ᶜ)).g.f 8).hom (cubeChain 8 eightOriginal) :=
  ConcreteCategory.congr_hom (congrArg (fun f => HomologicalComplex.Hom.f f 8) smallToLiteralEight_π) _
def literalEightClass := moduleHomologyClass ((integralRelativeChains ({(0:V 8)}ᶜ)).sc 8) literalEightCycle
theorem literalEight_comp : smallToLiteralEquiv8 small8CubeClass = literalEightClass :=
  moduleHomologyClass_map _ small8CubeCycle
theorem eight_true_local_calibration :
    ∃ e : integralLocalHomology 8 (0:V 8) ≃ₗ[ℤ] ℤ, e literalEightClass = 1 ∧ ∀ v,v = (e v) • literalEightClass := by
  obtain ⟨L,cl,h⟩ := genuine_four_integral_cocycle
  obtain ⟨Z,hZ⟩ := small8_homology_eval L cl
  have hv : eightClosedCup L (cubeChain 8 eightOriginal) = 1 := eight_cup_actual_value L h
  have hz : Z small8CubeClass = 1 := (hZ _ small8CubeCycle rfl).trans hv
  let F := Z.comp smallToLiteralEquiv8.symm.toLinearMap
  have hc : F literalEightClass = 1 := by
    change Z (smallToLiteralEquiv8.symm literalEightClass) = 1
    rw [←literalEight_comp,LinearEquiv.symm_apply_apply];exact hz
  let er := integralSupportTopRank (K:={(0:V 8)}) 6 (by simp [V]) (mem_singleton _) ((convex_singleton (𝕜:=ℝ) (0:V 8)).starConvex (mem_singleton _)) (isCompact_singleton)
  let e := calibratedRankOne er F literalEightClass hc
  have he : e literalEightClass = 1 := hc
  refine ⟨e,he,fun v => e.injective ?_⟩
  simp [he]
#print axioms eight_true_local_calibration
#print axioms literalEightCycle_chain
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
