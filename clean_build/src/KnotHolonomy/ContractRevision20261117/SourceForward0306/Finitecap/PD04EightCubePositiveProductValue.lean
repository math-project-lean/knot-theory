import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04GenuineFourIntegralCocycle
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04EightBlockCubeFaces
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology Convexity
open KnotHolonomy.FullContracts20261013.ExceptionalPairing KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261026.NativeActualSourceLocalSquare
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
abbrev RawFourSimplex := StdSimplex ℝ (Fin 5) → V 4
def actualFourProbe (L : fourPointChains.X 4 →ₗ[ℤ] ℤ) (σ : RawFourSimplex) : ℤ := by
  classical
  exact if h : Continuous σ then L (fourPointProj (integralSimplexChain 4 ((integralSingularSimplexEquiv 4 (V 4)).symm ⟨σ,h⟩))) else 0
theorem actualFourProbe_on (L : fourPointChains.X 4 →ₗ[ℤ] ℤ) (σ : C(StdSimplex ℝ (Fin 5),(V 4))) :
    actualFourProbe L σ = L (fourPointProj (integralSimplexChain 4 ((integralSingularSimplexEquiv 4 (V 4)).symm σ))) := by
  simp [actualFourProbe,σ.continuous]; rfl
theorem actualFourProbe_outside (L : fourPointChains.X 4 →ₗ[ℤ] ℤ) (σ : RawFourSimplex) (o : ∀ t, σ t ≠ 0) : actualFourProbe L σ = 0 := by
  classical
  by_cases hc : Continuous σ
  · let A := ({(0:(V 4))}ᶜ : Set (V 4))
    let g : C(StdSimplex ℝ (Fin 5),A) := ⟨fun t => ⟨σ t,o t⟩,hc.subtype_mk _⟩
    let f := singularSubspaceInclusion A
    let s := (integralSingularSimplexEquiv 4 A).symm g
    have h : ((integralSingularChainMap f).f 4).hom (integralSimplexChain 4 s) = integralSimplexChain 4 ((integralSingularSimplexEquiv 4 (V 4)).symm ⟨σ,hc⟩) := by
      rw [integralSimplexChain_map]; apply congrArg (integralSimplexChain 4)
      apply (integralSingularSimplexEquiv 4 (V 4)).injective; apply ContinuousMap.ext; intro t;rfl
    simp only [actualFourProbe,dif_pos hc]
    rw [←h]; change L (((CategoryTheory.Limits.cokernel.π (integralSingularChainMap f)).f 4).hom _) = 0
    rw [(chainCokernelπ_eq_zero_iff _ _ _).2 ⟨_,rfl⟩,map_zero]
  · simp [actualFourProbe,hc]
theorem actualFourProbe_original_sum (L : fourPointChains.X 4 →ₗ[ℤ] ℤ) :
    (∑ π : permN 4,(Equiv.Perm.sign π : ℤ) * actualFourProbe L (cubeSimplexValue 4 π)) = L (fourPointProj (cubeChain 4 fourOriginal)) := by
  unfold cubeChain;rw [map_sum,map_sum]
  apply Finset.sum_congr rfl;intro π _
  change _ * actualFourProbe L (fourOriginal π) = _
  rw [actualFourProbe_on,map_zsmul,map_zsmul,zsmul_eq_mul];rfl
theorem genuine_four_square_evaluation (L : fourPointChains.X 4 →ₗ[ℤ] ℤ) (one : L (fourPointProj (cubeChain 4 fourOriginal)) = 1) :
    (∑ π : permN 8,(Equiv.Perm.sign π : ℤ) * (actualFourProbe L (awProjected44 π false) * actualFourProbe L (awProjected44 π true))) = 1 := by
  let F := fun π : permN 8 => (Equiv.Perm.sign π : ℤ) * (actualFourProbe L (awProjected44 π false) * actualFourProbe L (awProjected44 π true))
  change ∑ π, F π = 1
  have miss : ∀ π, (∃ i : Fin 4, 4 ≤ (π.symm (Fin.castAdd 4 i)).val) → F π = 0 := by
    rintro π ⟨i,hi⟩
    have z := actualFourProbe_outside L (awProjected44 π false) (fun t ht => by have eq := missed_projected44 π hi t;rw [ht] at eq;change (0:ℝ) = -1 at eq;norm_num at eq)
    simp [F,z]
  rw [sum_preserved_blocks 4 4 F miss]
  let G := fun π : permN 4 => (Equiv.Perm.sign π : ℤ) * actualFourProbe L (cubeSimplexValue 4 π)
  have val (w : permN 4 × permN 4) : F (blockPerm 4 4 w) = G w.1 * G w.2 := by
    unfold F G
    rw [blockPerm_sign 4 4 w,show awProjected44 (blockPerm 4 4 w) false = cubeSimplexValue 4 w.1 from funext (preserved_projected44 w false),show awProjected44 (blockPerm 4 4 w) true = cubeSimplexValue 4 w.2 from funext (preserved_projected44 w true)];ring
  simp_rw [val]
  rw [Fintype.sum_prod_type]
  simp_rw [←Finset.mul_sum,←Finset.sum_mul]
  have eq : (∑ π,G π) = 1 := (actualFourProbe_original_sum L).trans one
  rw [eq,mul_one]
#print axioms genuine_four_square_evaluation
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
