import SC25ThreeSuspensionCube
import SC25SuspensionChainReadback

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology Convexity
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25

private theorem int_smul_negative_sum {M : Type} [AddCommGroup M]
    (a : Equiv.Perm (Fin 3) → ℤ) (v : Equiv.Perm (Fin 3) → Fin 4 → M) :
    (∑ π, a π • (-(∑ i, v π i))) = -(∑ π, ∑ i, a π • v π i) := by
  calc
    _ = ∑ π, -(∑ i, a π • v π i) := by
      apply Finset.sum_congr rfl
      intro π _
      exact (smul_neg (a π) (∑ i, v π i)).trans
        (congrArg Neg.neg Finset.smul_sum)
    _ = _ := by rw [Finset.sum_neg_distrib]

def suspensionPermutationEquiv : Equiv.Perm (Fin 3) × Fin 4 ≃ Equiv.Perm (Fin 4) :=
  Equiv.ofBijective (fun z => suspensionPermutation z.1 z.2) suspensionPermutation_bijective

theorem suspensionCube_signed_sum :
    (∑ π : Equiv.Perm (Fin 3), ∑ i : Fin 4,
      (Equiv.Perm.sign π : ℤ) • ((-1 : ℤ)^i.val • integralSimplexChain 4
        (PD04.simplexOfVertices (cubeVertex 4 (suspensionPermutation π i))))) =
      cubeChain 4 PD04.fourOriginal := by
  calc
    _ = ∑ z : Equiv.Perm (Fin 3) × Fin 4,
        (Equiv.Perm.sign (suspensionPermutation z.1 z.2) : ℤ) • integralSimplexChain 4
          (PD04.simplexOfVertices (cubeVertex 4 (suspensionPermutation z.1 z.2))) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro π _
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_smul,suspensionPermutation_sign,mul_comm]
    _ = _ := by
      change (∑ z : Equiv.Perm (Fin 3) × Fin 4,
        (Equiv.Perm.sign (suspensionPermutationEquiv z) : ℤ) • integralSimplexChain 4
          (PD04.simplexOfVertices (cubeVertex 4 (suspensionPermutationEquiv z)))) =
        ∑ ρ : Equiv.Perm (Fin 4), (Equiv.Perm.sign ρ : ℤ) • integralSimplexChain 4
          (PD04.simplexOfVertices (cubeVertex 4 ρ))
      exact suspensionPermutationEquiv.sum_comp
        (fun ρ : Equiv.Perm (Fin 4) => (Equiv.Perm.sign ρ : ℤ) •
          (integralSimplexChain 4 (PD04.simplexOfVertices (cubeVertex 4 ρ)) :
            Chain 4 (PD04.V 4)))

/-- The original negative alternating singular prism inserts the normal
coordinate at axis zero. Its literal signed cube readback is therefore
the negative of the unchanged original four-cube. -/
theorem threeSuspensionH_cube :
    ((threeSuspensionH.singularChainComplexFunctorObjMap integralSingularCoefficients).hom
      3 4).hom (cubeChain 3 PD06.threeOriginal) =
        -(cubeChain 4 PD04.fourOriginal) := by
  change ((threeSuspensionH.singularChainComplexFunctorObjMap integralSingularCoefficients).hom
      3 4).hom
        (∑ π : Equiv.Perm (Fin 3), (Equiv.Perm.sign π : ℤ) • integralSimplexChain 3
          (PD04.simplexOfVertices (cubeVertex 3 π))) = _
  simp only [map_sum,map_zsmul]
  calc
    _ = ∑ π : Equiv.Perm (Fin 3), (Equiv.Perm.sign π : ℤ) •
        (-(∑ i : Fin 4, (-1 : ℤ)^i.val • integralSimplexChain 4
          (PD04.simplexOfVertices (cubeVertex 4 (suspensionPermutation π i))))) := by
      apply Finset.sum_congr rfl
      intro π _
      apply congrArg (fun z => (Equiv.Perm.sign π : ℤ) • z)
      have h := integralHomotopy_simplex threeSuspensionH 3
        (PD04.simplexOfVertices (cubeVertex 3 π))
      simpa only [threeSuspension_simplex] using h
    _ = -(∑ π : Equiv.Perm (Fin 3), ∑ i : Fin 4,
        (Equiv.Perm.sign π : ℤ) • ((-1 : ℤ)^i.val • integralSimplexChain 4
          (PD04.simplexOfVertices (cubeVertex 4 (suspensionPermutation π i))))) := by
      exact int_smul_negative_sum (fun π => (Equiv.Perm.sign π : ℤ))
        (fun π i => (-1 : ℤ)^i.val • integralSimplexChain 4
          (PD04.simplexOfVertices (cubeVertex 4 (suspensionPermutation π i))))
    _ = _ := congrArg Neg.neg suspensionCube_signed_sum

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
