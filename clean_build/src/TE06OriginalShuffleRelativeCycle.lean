import TE06OriginalShufflePunctureNaturality

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW TE04.NormalizedProduct
open KnotHolonomy.Topology.SingularLoopClass

abbrev originalPunctureSupports (X : TopCat.{0}) (x : X) (r : ℕ) :=
  originalSubspaceChainSupport X (puncture X x) r

def originalPunctureRelativeCycle (X : TopCat.{0}) (x : X) (r : ℕ)
    (a : (chainComplexQ X).X (r+1)) : Prop :=
  (chainComplexQ X).d (r+1) r a ∈ originalPunctureSupports X x r

def originalPunctureRelativeCongruent (X : TopCat.{0}) (x : X) (r : ℕ)
    (a b : (chainComplexQ X).X r) : Prop :=
  ∃ z : (chainComplexQ X).X (r+1),
    a - b - (chainComplexQ X).d (r+1) r z ∈ originalPunctureSupports X x r

theorem originalShufflePure_sub_left (X Y : TopCat.{0}) (r p q : ℕ) (h : p+q=r)
    (a a' : (chainComplexQ X).X p) (b : (chainComplexQ Y).X q) :
    originalShufflePure X Y r p q h (a-a') b =
      originalShufflePure X Y r p q h a b - originalShufflePure X Y r p q h a' b := by
  let M : awTotal X Y r →ₗ[ℚ] (chainComplexQ (actualProduct X Y)).X r :=
    ((actualShuffleChainMap X Y).f r).hom
  let I := awTotalInclusion X Y r (⟨(p,q),h⟩ : Bidegree r)
  change M (I ((a-a') ⊗ₜ[ℚ] b)) = M (I (a ⊗ₜ[ℚ] b)) - M (I (a' ⊗ₜ[ℚ] b))
  rw [TensorProduct.sub_tmul, map_sub, map_sub]

theorem originalShufflePure_sub_right (X Y : TopCat.{0}) (r p q : ℕ) (h : p+q=r)
    (a : (chainComplexQ X).X p) (b b' : (chainComplexQ Y).X q) :
    originalShufflePure X Y r p q h a (b-b') =
      originalShufflePure X Y r p q h a b - originalShufflePure X Y r p q h a b' := by
  let M : awTotal X Y r →ₗ[ℚ] (chainComplexQ (actualProduct X Y)).X r :=
    ((actualShuffleChainMap X Y).f r).hom
  let I := awTotalInclusion X Y r (⟨(p,q),h⟩ : Bidegree r)
  change M (I (a ⊗ₜ[ℚ] (b-b'))) = M (I (a ⊗ₜ[ℚ] b)) - M (I (a ⊗ₜ[ℚ] b'))
  rw [TensorProduct.tmul_sub, map_sub, map_sub]

theorem originalShuffle22_puncture_relativeCycle (X Y : TopCat.{0}) (x : X) (y : Y)
    (a : (chainComplexQ X).X 2) (b : (chainComplexQ Y).X 2)
    (ha : originalPunctureRelativeCycle X x 1 a) (hb : originalPunctureRelativeCycle Y y 1 b) :
    originalPunctureRelativeCycle (actualProduct X Y) (x,y) 3
      (original22ShuffleCycleChain X Y a b) := by
  let L := originalShufflePure X Y 3 1 2 rfl ((chainComplexQ X).d 2 1 a) b
  let R := originalShufflePure X Y 3 2 1 rfl a ((chainComplexQ Y).d 2 1 b)
  have hm : (chainComplexQ (actualProduct X Y)).d 4 3 (original22ShuffleCycleChain X Y a b) = L+R := by
    have h := originalShufflePure_boundary X Y 1 1 a b
    change (chainComplexQ (actualProduct X Y)).d 4 3 (original22ShuffleCycleChain X Y a b) =
      L + ((-1 : ℤ)^2) • R at h
    simpa only [show (-1 : ℤ)^2=1 by norm_num, one_zsmul] using h
  change (chainComplexQ (actualProduct X Y)).d 4 3 (original22ShuffleCycleChain X Y a b) ∈
    originalPunctureSupports (actualProduct X Y) (x,y) 3
  rw [hm]
  exact (originalPunctureSupports (actualProduct X Y) (x,y) 3).add_mem
    (originalShufflePure_left_puncture X Y x y 3 1 2 rfl _ b ha)
    (originalShufflePure_right_puncture X Y x y 3 2 1 rfl a _ hb)

#print axioms originalShufflePure_sub_left
#print axioms originalShufflePure_sub_right
#print axioms originalShuffle22_puncture_relativeCycle

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
