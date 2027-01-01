import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.TE04OriginalSignedTensorAlgebra
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.TE04UniversalProductRelative

/-! Source-only CP025 actual all-tensor and normalized homotopy assembly.
This is not a new imposed abstract equivalent pair. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped DirectSum TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.NormalizedProduct
open TE03.PureAW
open TE04.UniversalProduct
open KnotHolonomy.Topology.SingularLoopClass

private theorem tensorH_zero_eq (X Y : TopCat.{0}) :
    originalTensorHAdj X Y 0 ≫ awTotalBoundary X Y 0 =
      𝟙 (awTotal X Y 0) - originalTensorPTotal X Y 0 := by
  apply ModuleCat.hom_ext
  apply DirectSum.linearMap_ext ℚ
  intro c
  apply TensorProduct.ext'
  intro u v
  rcases c with ⟨⟨p,q⟩, h⟩
  change p + q = 0 at h
  have hp : p = 0 := by omega
  have hq : q = 0 := by omega
  subst p
  subst q
  exact originalTensorH_zero_pure X Y u v

private theorem tensorH_succ_eq (X Y : TopCat.{0}) (n : ℕ) :
    awTotalBoundary X Y n ≫ originalTensorHAdj X Y n +
      originalTensorHAdj X Y (n + 1) ≫ awTotalBoundary X Y (n + 1) =
        𝟙 (awTotal X Y (n + 1)) - originalTensorPTotal X Y (n + 1) := by
  apply ModuleCat.hom_ext
  apply DirectSum.linearMap_ext ℚ
  intro c
  apply TensorProduct.ext'
  intro u v
  exact originalTensorH_succ_pure X Y n c.1.1 c.1.2 c.property u v

def originalTensorH (X Y : TopCat.{0}) (i j : ℕ) :
    (awTotalComplex X Y).X i ⟶ (awTotalComplex X Y).X j :=
  if h : i + 1 = j then
    originalTensorHAdj X Y i ≫ eqToHom (congrArg (awTotalComplex X Y).X h)
  else 0

@[simp] theorem originalTensorH_succ (X Y : TopCat.{0}) (i : ℕ) :
    originalTensorH X Y i (i + 1) = originalTensorHAdj X Y i := by
  rw [originalTensorH, dif_pos rfl]
  change originalTensorHAdj X Y i ≫ 𝟙 (awTotal X Y (i + 1)) = _
  exact Category.comp_id _

def originalTensorProjectionHomotopy (X Y : TopCat.{0}) :
    Homotopy (𝟙 (awTotalComplex X Y)) (originalTensorP X Y) where
  hom := originalTensorH X Y
  zero i j h := by simp [originalTensorH, show i + 1 ≠ j from h]
  comm i := by
    cases i with
    | zero =>
      rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, zero_add,
        originalTensorH_succ, awTotalComplex_d]
      exact sub_eq_iff_eq_add.mp (tensorH_zero_eq X Y).symm
    | succ i =>
      rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex,
        originalTensorH_succ, originalTensorH_succ, awTotalComplex_d, awTotalComplex_d]
      exact sub_eq_iff_eq_add.mp (tensorH_succ_eq X Y i).symm

/-- The other original unnormalized homotopy uses exact (1−AW sh) in
the same tensor. No merely homological inverse substituted for it. -/
def originalTensorRawHomotopy (X Y : TopCat.{0}) :
    Homotopy (𝟙 (awTotalComplex X Y)) (actualShuffleChainMap X Y ≫ actualAWChainMap X Y) := by
  let C := awTotalComplex X Y
  let J : C ⟶ C := actualShuffleChainMap X Y ≫ actualAWChainMap X Y
  let D : C ⟶ C := 𝟙 C - J
  have hd : D ≫ originalTensorP X Y = 0 := by
    change (𝟙 C - (actualShuffleChainMap X Y ≫ actualAWChainMap X Y)) ≫ originalTensorP X Y = 0
    rw [Preadditive.sub_comp, Category.id_comp]
    have he : (actualShuffleChainMap X Y ≫ actualAWChainMap X Y) ≫ originalTensorP X Y =
        originalTensorP X Y := by
      simpa only [Category.assoc] using actual_AS_preserves_original_tensor_projection X Y
    rw [he, sub_self]
  have h : Homotopy D 0 :=
    (Homotopy.ofEq (Category.comp_id D).symm).trans
      (((originalTensorProjectionHomotopy X Y).compLeft D).trans (Homotopy.ofEq hd))
  exact (Homotopy.equivSubZero (f := 𝟙 C) (g := J)).symm h

/-- The exact maps on the old unnormalized product and signed tensor. -/
def originalRawProductEquivalence (X Y : TopCat.{0}) :
    HomotopyEquiv (chainComplexQ (actualProduct X Y)) (awTotalComplex X Y) where
  hom := actualAWChainMap X Y
  inv := actualShuffleChainMap X Y
  homotopyHomInvId := (originalProductHomotopy X Y).symm
  homotopyInvHomId := (originalTensorRawHomotopy X Y).symm

/-- Product direction on the exact normalized maps. First transfer original
K with AD07 p/i, then transfer original tensor H between the genuine maps.
This does not rely on preserving degenerate tensors by the auxiliary K. -/
def originalNormalizedProductHomotopy (X Y : TopCat.{0}) :
    Homotopy (𝟙 (ProductN X Y)) (originalNormalizedAW X Y ≫ originalNormalizedShuffle X Y) := by
  let I := productI X Y
  let P := productP X Y
  let A := actualAWChainMap X Y
  let S := actualShuffleChainMap X Y
  have hi : I ≫ P = 𝟙 (ProductN X Y) :=
    splitInclusion_projection _ _ (AD07.actual.p_idempotent (TopCat.toSSet.obj (actualProduct X Y)))
  have h₁ : Homotopy (𝟙 (ProductN X Y)) (I ≫ A ≫ S ≫ P) := by
    have h := ((originalProductHomotopy X Y).compLeft I).compRight P
    simpa only [originalShAWMap, Category.comp_id, hi, Category.assoc] using h
  have ht : tensorP X Y ≫ tensorI X Y = originalTensorP X Y :=
    splitProjection_inclusion _ _
  have he : originalNormalizedAW X Y ≫ originalNormalizedShuffle X Y =
      I ≫ A ≫ originalTensorP X Y ≫ S ≫ P := by
    rw [← ht]
    simp only [originalNormalizedAW, originalNormalizedShuffle, I, P, A, S, Category.assoc]
  have h₂ : Homotopy (I ≫ A ≫ S ≫ P) (I ≫ A ≫ originalTensorP X Y ≫ S ≫ P) := by
    simpa only [Category.comp_id, Category.assoc] using
      (((originalTensorProjectionHomotopy X Y).compLeft (I ≫ A)).compRight (S ≫ P))
  exact h₁.trans (h₂.trans (Homotopy.ofEq he.symm))

#print axioms originalRawProductEquivalence
#print axioms originalTensorProjectionHomotopy
#print axioms originalNormalizedProductHomotopy

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.NormalizedProduct
