import TE06OriginalRawAWCup
import TE06OriginalCochainHomotopy

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW TE04.NormalizedProduct
open KnotHolonomy.Topology.SingularLoopClass

def originalFactorProjected (X : TopCat.{0}) (p : ℕ) (a : RationalFunctional X p) :
    RationalFunctional X p :=
  a.comp ((originalAD07P X).f p).hom

private theorem original_projected_eval_block (X Y : TopCat.{0}) (p q : ℕ)
    (a : RationalFunctional X p) (b : RationalFunctional Y q) (z : awTarget X Y p q) :
    tensorRationalFunctional X Y p q a b (originalTensorPBlock X Y p q z) =
      tensorRationalFunctional X Y p q (originalFactorProjected X p a) (originalFactorProjected Y q b) z := by
  let F := (tensorRationalFunctional X Y p q a b).comp (originalTensorPBlock X Y p q)
  let G := tensorRationalFunctional X Y p q (originalFactorProjected X p a) (originalFactorProjected Y q b)
  have h : F = G := by
    apply TensorProduct.ext'
    intro u v
    change tensorRationalFunctional X Y p q a b (originalTensorPBlock X Y p q (u ⊗ₜ[ℚ] v)) =
      G (u ⊗ₜ[ℚ] v)
    simp only [originalTensorPBlock, TensorProduct.map_tmul]
    change tensorRationalFunctional X Y p q a b (((originalAD07P X).f p u) ⊗ₜ[ℚ] ((originalAD07P Y).f q v)) =
      tensorRationalFunctional X Y p q (originalFactorProjected X p a) (originalFactorProjected Y q b) (u ⊗ₜ[ℚ] v)
    rw [tensorRationalFunctional_pure, tensorRationalFunctional_pure]
    rfl
  exact congrArg (fun L : awTarget X Y p q →ₗ[ℚ] ℚ => L z) h

theorem originalNormalizedCross_eq_raw_projected (X Y : TopCat.{0}) (p q : ℕ)
    (a : RationalFunctional X p) (b : RationalFunctional Y q) :
    originalCrossAWFunctional X Y p q (actualAWChainMap X Y) a b =
      originalRawCrossFunctional X Y p q (originalFactorProjected X p a) (originalFactorProjected Y q b) := by
  apply LinearMap.ext
  intro z
  let w : awTotal X Y (p+q) := (actualAWChainMap X Y).f (p+q) z
  let c : Bidegree (p+q) := ⟨(p,q),rfl⟩
  change tensorRationalFunctional X Y p q a b
      (awTotalComponent X Y (p+q) c (originalTensorPTotal X Y (p+q) w)) =
    tensorRationalFunctional X Y p q (originalFactorProjected X p a) (originalFactorProjected Y q b)
      (awTotalComponent X Y (p+q) c w)
  rw [originalTensorPTotal_component]
  exact original_projected_eval_block X Y p q a b _

theorem originalNormalizedCup_eq_raw_projected (X : TopCat.{0}) (p q : ℕ)
    (a : RationalFunctional X p) (b : RationalFunctional X q) :
    originalAWCupFunctional X p q a b =
      originalRawCupFunctional X p q (originalFactorProjected X p a) (originalFactorProjected X q b) :=
  congrArg (originalRationalPull (originalDiagonal X) (p+q))
    (originalNormalizedCross_eq_raw_projected X X p q a b)

theorem originalFactor_projection_diff_boundary (X : TopCat.{0}) (m : ℕ)
    (a : RationalFunctional X (m+1)) (ha : OriginalRationalCocycle X (m+1) a) :
    a - originalFactorProjected X (m+1) a =
      originalRationalDelta X m
        (a.comp (AD07.Normalization.H (TopCat.toSSet.obj X) m (m+1)).hom) := by
  let H := AD07.Normalization.homotopy (TopCat.toSSet.obj X)
  have h := rationalCochain_difference_of_actual_homotopy H m a ha
  change a.comp LinearMap.id - originalFactorProjected X (m+1) a =
    originalRationalDelta X m (a.comp (AD07.Normalization.H (TopCat.toSSet.obj X) m (m+1)).hom) at h
  simpa only [LinearMap.comp_id] using h

theorem originalFactor_projection_zero_degree (X : TopCat.{0}) (a : RationalFunctional X 0) :
    originalFactorProjected X 0 a = a := by
  change a.comp ((AD07.Normalization.p (TopCat.toSSet.obj X)).f 0).hom = a
  rw [AD07.Normalization.p_zero]
  exact LinearMap.comp_id a

#print axioms originalNormalizedCross_eq_raw_projected
#print axioms originalNormalizedCup_eq_raw_projected
#print axioms originalFactor_projection_diff_boundary
#print axioms originalFactor_projection_zero_degree

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
