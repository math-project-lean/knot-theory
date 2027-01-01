import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04EightSmallPairIntegralCochain
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04EightCubeEndpointSmallness
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology Convexity
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped BigOperators Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
def eightFaceSum (i : Fin 9) : Chain 7 (V 8) := ∑ π : Equiv.Perm (Fin 8), (Equiv.Perm.sign π : ℤ) • integralSimplexChain 7 (eightFace π i)
private theorem innerSum8 (i : Fin 9) (ip : 0 < i.val) (il : i.val < 8) : eightFaceSum i = 0 := by
  classical
  let S := faceSwap i ip il
  unfold eightFaceSum
  apply Finset.sum_ninvolution (g := fun π : Equiv.Perm (Fin 8) => π * S)
  · intro π
    have hf : eightFace (π * S) i = eightFace π i := cube_face_swapped i ip il π
    have hs := congrArg (fun a : ℤˣ => (a:ℤ)) (cube_sign_swapped i ip il π)
    change ((Equiv.Perm.sign (π*S)):ℤ) = -((Equiv.Perm.sign π):ℤ) at hs
    rw [hs,hf];simp
  · intro π _ h
    exact distinct_steps i ip il (Equiv.mul_swap_eq_iff.mp h)
  · intro π;exact Finset.mem_univ _
  · intro π;exact Equiv.mul_swap_mul_self _ _ π
theorem eightCube_chain_boundary : ((integralSingularChains (V 8)).d 8 7).hom (cubeChain 8 eightOriginal) = eightFaceSum 0 + eightFaceSum 8 := by
  calc
    _ = ∑ i : Fin 9, (-1:ℤ)^i.val • eightFaceSum i := by
      unfold cubeChain
      simp only [map_sum,map_zsmul,integralSimplexChain_boundary,←Finset.sum_zsmul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl;intro i _
      unfold eightFaceSum;rw [←Finset.sum_zsmul]
      apply Finset.sum_congr rfl;intro π _
      simp only [←mul_zsmul];rw [mul_comm];rfl
    _ = _ := by simp [Fin.sum_univ_succ,innerSum8 (1:Fin 9) (by decide) (by decide),innerSum8 (2:Fin 9) (by decide) (by decide),innerSum8 (3:Fin 9) (by decide) (by decide),innerSum8 (4:Fin 9) (by decide) (by decide),innerSum8 (5:Fin 9) (by decide) (by decide),innerSum8 (6:Fin 9) (by decide) (by decide),innerSum8 (7:Fin 9) (by decide) (by decide)]
def small8CubeChain := ((small8.chainComplexπ CZ).f 8).hom (cubeChain 8 eightOriginal)
theorem small8CubeCycle_closed : ((small8.chainComplex CZ).d 8 7).hom small8CubeChain = 0 := by
  have eq := ConcreteCategory.congr_hom ((small8.chainComplexπ CZ).comm 8 7) (cubeChain 8 eightOriginal)
  change _ = _ at eq
  calc
    _ = ((small8.chainComplexπ CZ).f 7).hom (((integralSingularChains _).d 8 7).hom (cubeChain 8 eightOriginal)) := eq
    _ = 0 := by
      rw [eightCube_chain_boundary,map_add]
      have z (b : Bool) : ((small8.chainComplexπ CZ).f 7).hom (eightFaceSum (if b then 8 else 0)) = 0 := by
        unfold eightFaceSum;rw [map_sum];apply Finset.sum_eq_zero;intro π _
        rw [map_zsmul,small8_projection_kills _ _ (eight_endpoint_small π b)]; exact zsmul_zero _
      exact (congrArg₂ (·+·) (z false) (z true)).trans (zero_add _)
def small8CubeCycle : ((small8.chainComplex CZ).sc 8).g.hom.ker := by
  refine ⟨small8CubeChain,?_⟩
  change ((small8.chainComplex CZ).dFrom 8).hom small8CubeChain = 0
  rw [HomologicalComplex.dFrom_eq _ (show (ComplexShape.down ℕ).Rel 8 7 from rfl)]
  change (((small8.chainComplex CZ).xNextIso (show (ComplexShape.down ℕ).Rel 8 7 from rfl)).inv.hom) (((small8.chainComplex CZ).d 8 7).hom small8CubeChain) = 0
  rw [small8CubeCycle_closed];exact map_zero _
def small8CubeClass := moduleHomologyClass ((small8.chainComplex CZ).sc 8) small8CubeCycle
#print axioms small8CubeClass
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
