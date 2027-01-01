import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04FourCubeTrueSmallCycle
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04IntegerPairingHomology
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04IntegralLiteralSmallComparison
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04CalibratedRankOneEquivalence
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
def smallToLiteralEquiv : ((small4.chainComplex CZ).homology 4) ≃ₗ[ℤ] integralLocalHomology 4 (0:V 4) := by
  letI := smallToLiteralFour_isIso 4
  exact (asIso (HomologicalComplex.homologyMap smallToLiteralFour 4)).toLinearEquiv
def literalFourCycle := moduleCycleMap ((HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 4).map smallToLiteralFour) small4CubeCycle
theorem literalFourCycle_chain : literalFourCycle.val = ((integralRelativeChainSequence ({(0:V 4)}ᶜ)).g.f 4).hom (cubeChain 4 fourOriginal) :=
  ConcreteCategory.congr_hom (congrArg (fun f => HomologicalComplex.Hom.f f 4) smallToLiteralFour_π) _
def literalFourClass := moduleHomologyClass ((integralRelativeChains ({(0:V 4)}ᶜ)).sc 4) literalFourCycle
theorem literalFour_comp : smallToLiteralEquiv small4CubeClass = literalFourClass :=
  moduleHomologyClass_map _ small4CubeCycle
theorem four_true_local_calibration :
    ∃ e : integralLocalHomology 4 (0:V 4) ≃ₗ[ℤ] ℤ, e literalFourClass = 1 ∧ ∀ v,v = (e v) • literalFourClass := by
  obtain ⟨L,cl,h⟩ := actual_four_probe_positive
  obtain ⟨Z,hZ⟩ := small4_homology_eval L cl
  have hv : fourClosedCup L (cubeChain 4 fourOriginal) = 1 := by
    unfold fourClosedCup; rw [original_four_cube_shuffle_expansion,map_sum]
    simp only [map_zsmul,zsmul_eq_mul,z22Cup_simplex,z22Val]
    convert h using 1
    apply Finset.sum_congr rfl; intro u _
    rw [←physicalTwoProbe_readback L u false,←physicalTwoProbe_readback L u true];rfl
  have hz : Z small4CubeClass = 1 := (hZ _ small4CubeCycle rfl).trans hv
  let F := Z.comp smallToLiteralEquiv.symm.toLinearMap
  have hc : F literalFourClass = 1 := by
    change Z (smallToLiteralEquiv.symm literalFourClass) = 1
    rw [←literalFour_comp,LinearEquiv.symm_apply_apply];exact hz
  let er := integralSupportTopRank (K:={(0:V 4)}) 2 (by simp [V]) (mem_singleton _) ((convex_singleton (𝕜:=ℝ) (0:V 4)).starConvex (mem_singleton _)) (isCompact_singleton)
  let e := calibratedRankOne er F literalFourClass hc
  have he : e literalFourClass = 1 := hc
  refine ⟨e,he,fun v => e.injective ?_⟩
  simp [he]
#print axioms four_true_local_calibration
#print axioms literalFourCycle_chain
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
