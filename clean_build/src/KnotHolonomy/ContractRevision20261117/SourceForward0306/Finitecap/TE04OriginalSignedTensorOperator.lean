import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.TE04OriginalNormalizedMaps

/-! Exact source-only CP022: the actual AD07 tensor homotopy operator
in the original TE03 bidegrees, with the original right Koszul sign. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped TensorProduct DirectSum

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.NormalizedProduct
open TE03.PureAW
open KnotHolonomy.Topology.SingularLoopClass

abbrev originalAD07H (X : TopCat.{0}) (i j : ℕ) :
    (chainComplexQ X).X i ⟶ (chainComplexQ X).X j :=
  (AD07.actual.homotopy (TopCat.toSSet.obj X)).hom i j

def tensorPureAt (X Y : TopCat.{0}) (n p q : ℕ) (h : p + q = n)
    (a : (chainComplexQ X).X p) (b : (chainComplexQ Y).X q) : awTotal X Y n :=
  awTotalInclusion X Y n ⟨(p,q),h⟩ (a ⊗ₜ[ℚ] b)

def originalTensorHBlock (X Y : TopCat.{0}) (n : ℕ) (b : Bidegree n) :
    awSummand X Y b →ₗ[ℚ] awTotal X Y (n + 1) :=
  ((awTotalInclusion X Y (n + 1) ⟨(b.1.1 + 1, b.1.2), by have h := b.2; omega⟩).comp
       (TensorProduct.map (originalAD07H X b.1.1 (b.1.1 + 1)).hom LinearMap.id)) +
    ((-1 : ℤ)^b.1.1) •
      ((awTotalInclusion X Y (n + 1) ⟨(b.1.1, b.1.2 + 1), by have h := b.2; omega⟩).comp
        (TensorProduct.map ((originalAD07P X).f b.1.1).hom
          (originalAD07H Y b.1.2 (b.1.2 + 1)).hom))

def originalTensorHAdj (X Y : TopCat.{0}) (n : ℕ) : awTotal X Y n ⟶ awTotal X Y (n + 1) :=
  ModuleCat.ofHom (DirectSum.toModule ℚ (Bidegree n) (awTotal X Y (n + 1))
    (originalTensorHBlock X Y n))

theorem originalTensorHAdj_pure (X Y : TopCat.{0}) (n p q : ℕ) (h : p + q = n)
    (a : (chainComplexQ X).X p) (b : (chainComplexQ Y).X q) :
    originalTensorHAdj X Y n (tensorPureAt X Y n p q h a b) =
      tensorPureAt X Y (n + 1) (p + 1) q (by omega) (originalAD07H X p (p + 1) a) b +
        ((-1 : ℤ)^p) • tensorPureAt X Y (n + 1) p (q + 1) (by omega)
          ((originalAD07P X).f p a) (originalAD07H Y q (q + 1) b) := by
  change DirectSum.toModule ℚ (Bidegree n) (awTotal X Y (n + 1)) (originalTensorHBlock X Y n)
      (awTotalInclusion X Y n ⟨(p,q),h⟩ (a ⊗ₜ[ℚ] b)) = _
  rw [DirectSum.toModule_lof]
  simp only [originalTensorHBlock, LinearMap.comp_apply, LinearMap.add_apply,
    LinearMap.smul_apply, TensorProduct.map_tmul, LinearMap.id_apply] <;> rfl

theorem originalTensorPTotal_pure (X Y : TopCat.{0}) (n p q : ℕ) (h : p + q = n)
    (a : (chainComplexQ X).X p) (b : (chainComplexQ Y).X q) :
    originalTensorPTotal X Y n (tensorPureAt X Y n p q h a b) =
      tensorPureAt X Y n p q h ((originalAD07P X).f p a) ((originalAD07P Y).f q b) := by
  let c : Bidegree n := ⟨(p,q), h⟩
  let I := awTotalInclusion X Y n c
  let P := originalTensorPTotal X Y n
  let z : awTarget X Y p q := a ⊗ₜ[ℚ] b
  change P (I z) = I (((originalAD07P X).f p a) ⊗ₜ[ℚ] ((originalAD07P Y).f q b))
  calc
    _ = I (originalTensorPBlock X Y p q z) := originalTensorPTotal_inclusion X Y n c z
    _ = _ := congrArg I (TensorProduct.map_tmul ((originalAD07P X).f p).hom
      ((originalAD07P Y).f q).hom a b)

theorem originalTensor_d_pure_both (X Y : TopCat.{0}) (p q : ℕ)
    (a : (chainComplexQ X).X (p + 1)) (b : (chainComplexQ Y).X (q + 1)) :
    awTotalBoundary X Y (p + q + 1) (tensorPureAt X Y (p + q + 2) (p + 1) (q + 1)
        (by omega) a b) =
      tensorPureAt X Y (p + q + 1) p (q + 1) rfl ((chainComplexQ X).d (p + 1) p a) b +
        ((-1 : ℤ)^(p + 1)) • tensorPureAt X Y (p + q + 1) (p + 1) q (by omega)
          a ((chainComplexQ Y).d (q + 1) q b) := by
  unfold tensorPureAt
  rw [awTotalBoundary_inclusion_both]
  simp only [leftTensorBoundary, rightTensorBoundary, ModuleCat.hom_ofHom,
    TensorProduct.map_tmul, LinearMap.id_apply] <;> rfl

theorem originalTensor_d_pure_left (X Y : TopCat.{0}) (p : ℕ)
    (a : (chainComplexQ X).X (p + 1)) (b : (chainComplexQ Y).X 0) :
    awTotalBoundary X Y p (tensorPureAt X Y (p + 1) (p + 1) 0 rfl a b) =
      tensorPureAt X Y p p 0 rfl ((chainComplexQ X).d (p + 1) p a) b := by
  unfold tensorPureAt
  rw [awTotalBoundary_inclusion_leftOnly]
  simp only [leftTensorBoundary, ModuleCat.hom_ofHom, TensorProduct.map_tmul, LinearMap.id_apply] <;> rfl

theorem originalTensor_d_pure_right (X Y : TopCat.{0}) (q : ℕ)
    (a : (chainComplexQ X).X 0) (b : (chainComplexQ Y).X (q + 1)) :
    awTotalBoundary X Y q (tensorPureAt X Y (q + 1) 0 (q + 1) (by omega) a b) =
      tensorPureAt X Y q 0 q (by omega) a ((chainComplexQ Y).d (q + 1) q b) := by
  unfold tensorPureAt
  rw [awTotalBoundary_inclusion_rightOnly]
  simp only [rightTensorBoundary, ModuleCat.hom_ofHom, TensorProduct.map_tmul, LinearMap.id_apply] <;> rfl

#print axioms originalTensorHAdj_pure
#print axioms originalTensor_d_pure_both
#print axioms originalTensor_d_pure_left
#print axioms originalTensor_d_pure_right

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.NormalizedProduct
