import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04FourSmallPairIntegralCochain
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04FourCubeEndpointSmallness
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology Convexity
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped BigOperators Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
def fourFaceSum (i : Fin 5) : Chain 3 (V 4) := ∑ π : Equiv.Perm (Fin 4), (Equiv.Perm.sign π : ℤ) • integralSimplexChain 3 (fourFace π i)
private theorem innerSum (i : Fin 5) (ip : 0 < i.val) (il : i.val < 4) : fourFaceSum i = 0 := by
  classical
  let S := faceSwap i ip il
  unfold fourFaceSum
  apply Finset.sum_ninvolution (g := fun π : Equiv.Perm (Fin 4) => π * S)
  · intro π
    have hf : fourFace (π * S) i = fourFace π i := cube_face_swapped i ip il π
    have hs := congrArg (fun a : ℤˣ => (a:ℤ)) (cube_sign_swapped i ip il π)
    change ((Equiv.Perm.sign (π*S)):ℤ) = -((Equiv.Perm.sign π):ℤ) at hs
    rw [hs,hf];simp
  · intro π _ h
    exact distinct_steps i ip il (Equiv.mul_swap_eq_iff.mp h)
  · intro π;exact Finset.mem_univ _
  · intro π;exact Equiv.mul_swap_mul_self _ _ π
theorem fourCube_chain_boundary : ((integralSingularChains (V 4)).d 4 3).hom (cubeChain 4 fourOriginal) = fourFaceSum 0 + fourFaceSum 4 := by
  calc
    _ = ∑ i : Fin 5, (-1:ℤ)^i.val • fourFaceSum i := by
      unfold cubeChain
      simp only [map_sum,map_zsmul,integralSimplexChain_boundary,←Finset.sum_zsmul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl;intro i _
      unfold fourFaceSum;rw [←Finset.sum_zsmul]
      apply Finset.sum_congr rfl;intro π _
      simp only [←mul_zsmul];rw [mul_comm];rfl
    _ = _ := by simp [Fin.sum_univ_succ,innerSum (1:Fin 5) (by decide) (by decide),innerSum (2:Fin 5) (by decide) (by decide),innerSum (3:Fin 5) (by decide) (by decide)]
def small4CubeChain := ((small4.chainComplexπ CZ).f 4).hom (cubeChain 4 fourOriginal)
theorem small4CubeCycle_closed : ((small4.chainComplex CZ).d 4 3).hom small4CubeChain = 0 := by
  have eq := ConcreteCategory.congr_hom ((small4.chainComplexπ CZ).comm 4 3) (cubeChain 4 fourOriginal)
  change _ = _ at eq
  calc
    _ = ((small4.chainComplexπ CZ).f 3).hom (((integralSingularChains _).d 4 3).hom (cubeChain 4 fourOriginal)) := eq
    _ = 0 := by
      rw [fourCube_chain_boundary,map_add]
      have z (b : Bool) : ((small4.chainComplexπ CZ).f 3).hom (fourFaceSum (if b then 4 else 0)) = 0 := by
        unfold fourFaceSum;rw [map_sum];apply Finset.sum_eq_zero;intro π _
        rw [map_zsmul,small4_projection_kills _ _ (four_endpoint_small π b)]; exact zsmul_zero _
      exact (congrArg₂ (·+·) (z false) (z true)).trans (zero_add _)
def small4CubeCycle : ((small4.chainComplex CZ).sc 4).g.hom.ker := by
  refine ⟨small4CubeChain,?_⟩
  change ((small4.chainComplex CZ).dFrom 4).hom small4CubeChain = 0
  rw [HomologicalComplex.dFrom_eq _ (show (ComplexShape.down ℕ).Rel 4 3 from rfl)]
  change (((small4.chainComplex CZ).xNextIso (show (ComplexShape.down ℕ).Rel 4 3 from rfl)).inv.hom) (((small4.chainComplex CZ).d 4 3).hom small4CubeChain) = 0
  rw [small4CubeCycle_closed];exact map_zero _
def small4CubeClass := moduleHomologyClass ((small4.chainComplex CZ).sc 4) small4CubeCycle
#print axioms small4CubeClass
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
