import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04IntegralAW44Closed
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04EightCubePositiveProductValue
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Set Function DifferentialGeometry.Topology Convexity
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped BigOperators Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
open DG01
def physicalFourProbe (L : fourPointChains.X 4 →ₗ[ℤ] ℤ) (b : Bool) : Chain 4 (V 8) →ₗ[ℤ] ℤ :=
  L.comp (fourPointProj.comp ((integralSingularChainMap (blockProj44 b)).f 4).hom)
theorem physicalFourProbe_closed (L : fourPointChains.X 4 →ₗ[ℤ] ℤ) (hl : ∀ w,L ((fourPointChains.d 5 4).hom w) = 0) (b : Bool) (w : Chain 5 (V 8)) :
    physicalFourProbe L b (((integralSingularChains _).d 5 4).hom w) = 0 := by
  let m := integralSingularChainMap (blockProj44 b) ≫ (integralRelativeChainSequence ({(0:V 4)}ᶜ)).g
  have eq := ConcreteCategory.congr_hom (m.comm 5 4) w
  exact (congrArg L eq.symm).trans (hl _)
def eightOriginal (π : Equiv.Perm (Fin 8)) := vertexMap (cubeVertex 8 π)
def awSelect44 (b : Bool) : ⦋4⦌ ⟶ ⦋8⦌ := if b then awBack 4 4 else awFront 4 4
theorem awSelect44_vertex (b : Bool) : ⇑(awSelect44 b).toOrderHom = clock44 b := by
  funext i; cases b <;> apply Fin.ext <;> dsimp [awSelect44,clock44,awFront,awBack] <;> omega
theorem physicalFourProbe_readback (L : fourPointChains.X 4 →ₗ[ℤ] ℤ) (π : permN 8) (b : Bool) :
    physicalFourProbe L b (integralSimplexChain 4 (awSelect (TopCat.of (V 8)) (awSelect44 b) ((integralSingularSimplexEquiv 8 _).symm (eightOriginal π)))) =
      actualFourProbe L (awProjected44 π b) := by
  let σ := awSelect (TopCat.of (V 8)) (awSelect44 b) ((integralSingularSimplexEquiv 8 _).symm (eightOriginal π))
  let g := integralSingularSimplexMap 4 (blockProj44 b) σ
  have e : ⇑(integralSingularSimplexEquiv 4 _ g) = awProjected44 π b := by
    funext t;ext i
    change cubeSimplexValue 8 π (StdSimplex.map (awSelect44 b).toOrderHom t) (axis44 b i) = _
    rw [awSelect44_vertex];rfl
  rw [←e,actualFourProbe_on,Equiv.symm_apply_apply]
  change L (fourPointProj (((integralSingularChainMap (blockProj44 b)).f 4).hom (integralSimplexChain 4 σ))) = _
  rw [integralSimplexChain_map]
theorem eight_cup_actual_value (L : fourPointChains.X 4 →ₗ[ℤ] ℤ) (one : L (fourPointProj (cubeChain 4 fourOriginal)) = 1) :
    z44Cup (physicalFourProbe L false) (physicalFourProbe L true) (cubeChain 8 eightOriginal) = 1 := by
  have h := genuine_four_square_evaluation L one
  unfold cubeChain;rw [map_sum];simp only [map_zsmul,zsmul_eq_mul,z44Cup_simplex,z44Val]
  convert h using 1
  apply Finset.sum_congr rfl;intro π _
  rw [←physicalFourProbe_readback L π false,←physicalFourProbe_readback L π true];rfl
#print axioms eight_cup_actual_value
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
