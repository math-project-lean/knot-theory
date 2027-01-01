import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04GenuinePlaneIntegralCocycle
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04FourCubeAWDoubleEvaluation
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04OriginalSquareBoundaryEdges
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology Convexity
open KnotHolonomy.FullContracts20261013.ExceptionalPairing KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261026.NativeActualSourceLocalSquare
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
def actualPlaneProbe (L : planePointChains.X 2 →ₗ[ℤ] ℤ) (σ : RawTriangle) : ℤ := by
  classical
  exact if h : Continuous σ then L (planeTwoProj (integralSimplexChain 2 ((integralSingularSimplexEquiv 2 E2).symm ⟨σ,h⟩))) else 0
theorem actualPlaneProbe_on (L : planePointChains.X 2 →ₗ[ℤ] ℤ) (σ : C(StdSimplex ℝ (Fin 3),E2)) :
    actualPlaneProbe L σ = L (planeTwoProj (integralSimplexChain 2 ((integralSingularSimplexEquiv 2 E2).symm σ))) := by
  simp [actualPlaneProbe,σ.continuous]; rfl
theorem actualPlaneProbe_outside (L : planePointChains.X 2 →ₗ[ℤ] ℤ) (σ : RawTriangle) (o : ∀ t, σ t ≠ 0) : actualPlaneProbe L σ = 0 := by
  classical
  by_cases hc : Continuous σ
  · let A := ({(0:E2)}ᶜ : Set E2)
    let g : C(StdSimplex ℝ (Fin 3),A) := ⟨fun t => ⟨σ t,o t⟩,hc.subtype_mk _⟩
    let f := singularSubspaceInclusion A
    let s := (integralSingularSimplexEquiv 2 A).symm g
    have h : ((integralSingularChainMap f).f 2).hom (integralSimplexChain 2 s) = integralSimplexChain 2 ((integralSingularSimplexEquiv 2 E2).symm ⟨σ,hc⟩) := by
      rw [integralSimplexChain_map]; apply congrArg (integralSimplexChain 2)
      apply (integralSingularSimplexEquiv 2 E2).injective; apply ContinuousMap.ext; intro t;rfl
    simp only [actualPlaneProbe,dif_pos hc]
    rw [←h]; change L (((CategoryTheory.Limits.cokernel.π (integralSingularChainMap f)).f 2).hom _) = 0
    rw [(chainCokernelπ_eq_zero_iff _ _ _).2 ⟨_,rfl⟩,map_zero]
  · simp [actualPlaneProbe,hc]
theorem original_two_probe (L : planePointChains.X 2 →ₗ[ℤ] ℤ) : orderedTriangleValue (actualPlaneProbe L) =
    L (planeTwoProj (cubeChain 2 (originalPlaneCubeSimplex 0 1))) := by
  have h (b : Bool) : trueTriangle b = ⇑(originalPlaneCubeSimplex 0 1 (planePerm b)) := by
    funext t; simp [trueTriangle,originalPlaneCubeSimplex]
  rw [orderedTriangleValue,h,h,actualPlaneProbe_on,actualPlaneProbe_on,square_chain_expansion,map_sub,map_sub]
  rfl
theorem actual_four_probe_positive :
    ∃ L : planePointChains.X 2 →ₗ[ℤ] ℤ, (∀ w, L ((planePointChains.d 3 2).hom w) = 0) ∧
      (∑ u : Shuffle22Index, (blockSign u.2.1 * blockSign u.2.2 * shuffleSign22 u.1) *
        (actualPlaneProbe L (cube22Face u false) * actualPlaneProbe L (cube22Face u true))) = 1 := by
  obtain ⟨L,h,z⟩ := actual_plane_integral_cocycle
  exact ⟨L,h,by rw [actual_four_cube_AW_pairing _ _ (actualPlaneProbe_outside L),original_two_probe,z,mul_one]⟩
#print axioms actual_four_probe_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
