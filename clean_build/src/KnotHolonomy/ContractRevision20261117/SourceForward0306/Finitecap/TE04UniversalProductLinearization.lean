import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.TE04UniversalProductRealization
import Mathlib.LinearAlgebra.Finsupp.LSum

/-! Source-only checkpoint: finite universal ordinal-chain evaluation, recovery,
and exact original signed boundary. No normalization or TE04Data claim yet. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.UniversalProduct
open TE03.PureAW
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass

abbrev FormalChain (n m : ℕ) := OrdinalPair n m →₀ ℚ

def formalUnit {n m : ℕ} (a : OrdinalPair n m) : FormalChain n m :=
  Finsupp.single a 1

private theorem formalMap_ext {n m : ℕ} {V : Type} [AddCommMonoid V] [Module ℚ V]
    {f g : FormalChain n m →ₗ[ℚ] V}
    (h : ∀ a, f (formalUnit a) = g (formalUnit a)) : f = g := by
  apply (Finsupp.lift V ℚ (OrdinalPair n m)).symm.injective
  funext a
  simpa only [Finsupp.lift_symm_apply, formalUnit] using h a

def formalRealize (n m : ℕ) :
    FormalChain n m →ₗ[ℚ] (chainComplexQ (universalTop n)).X m :=
  Finsupp.lift _ ℚ _ (fun a => originalUnit (universalTop n) (realizePair a))

@[simp] theorem formalRealize_unit {n m : ℕ} (a : OrdinalPair n m) :
    formalRealize n m (formalUnit a) = originalUnit (universalTop n) (realizePair a) := by
  simp [formalRealize, formalUnit, Finsupp.sum_single_index]

/-- Recovery is only a linear left inverse on the universally realized
selector submodule; no face/chain property is asserted for other simplices. -/
private def recoverGenerator {n m : ℕ} (s : originalSimplex (universalTop n) m) :
    FormalChain n m := by
  classical
  exact if h : ∃ a : OrdinalPair n m, realizePair a = s then formalUnit h.choose else 0

private theorem recoverGenerator_image {n m : ℕ} (a : OrdinalPair n m) :
    recoverGenerator (realizePair a) = formalUnit a := by
  classical
  have h : ∃ b : OrdinalPair n m, realizePair b = realizePair a := ⟨a, rfl⟩
  rw [recoverGenerator, dif_pos h]
  exact congrArg formalUnit (realizePair_injective n m h.choose_spec)

def formalRecover (n m : ℕ) :
    (chainComplexQ (universalTop n)).X m ⟶ ModuleCat.of ℚ (FormalChain n m) :=
  Sigma.desc
    (fun s : originalSimplex (universalTop n) m => fromCoefficient (recoverGenerator s))

theorem formalRecover_originalUnit {n m : ℕ} (s : originalSimplex (universalTop n) m) :
    formalRecover n m (originalUnit (universalTop n) s) = recoverGenerator s := by
  change ((((TopCat.toSSet.obj (universalTop n)).ιChainComplex (R := rationalCoefficient) s) ≫
    formalRecover n m) (ULift.up (1 : ℚ))) = _
  simpa [formalRecover, SSet.ιChainComplex] using
    (@fromCoefficient_one (ModuleCat.of ℚ (FormalChain n m)) (recoverGenerator s))

theorem formalRecover_leftInverse (n m : ℕ) :
    Function.LeftInverse (formalRecover n m) (formalRealize n m) := by
  have h : (formalRecover n m).hom.comp (formalRealize n m) = LinearMap.id := by
    apply formalMap_ext
    intro a
    change formalRecover n m (formalRealize n m (formalUnit a)) = formalUnit a
    rw [formalRealize_unit, formalRecover_originalUnit, recoverGenerator_image]
  intro z
  exact congrArg (fun f : FormalChain n m →ₗ[ℚ] FormalChain n m => f z) h

theorem formalRealize_injective (n m : ℕ) : Function.Injective (formalRealize n m) :=
  (formalRecover_leftInverse n m).injective

def formalFace {n m : ℕ} (i : Fin (m + 2)) (a : OrdinalPair n (m + 1)) : OrdinalPair n m :=
  (SimplexCategory.δ i ≫ a.1, SimplexCategory.δ i ≫ a.2)

def formalBoundary (n m : ℕ) : FormalChain n (m + 1) →ₗ[ℚ] FormalChain n m :=
  Finsupp.lift _ ℚ _ (fun a =>
    ∑ i : Fin (m + 2), ((-1 : ℤ)^i.val) • formalUnit (formalFace i a))

def formalCone (n m : ℕ) : FormalChain n m →ₗ[ℚ] FormalChain n (m + 1) :=
  Finsupp.lift _ ℚ _ (fun a => formalUnit (prependPair a))

@[simp] theorem formalBoundary_unit {n m : ℕ} (a : OrdinalPair n (m + 1)) :
    formalBoundary n m (formalUnit a) =
      ∑ i : Fin (m + 2), ((-1 : ℤ)^i.val) • formalUnit (formalFace i a) := by
  simp [formalBoundary, formalUnit, Finsupp.sum_single_index]

@[simp] theorem formalCone_unit {n m : ℕ} (a : OrdinalPair n m) :
    formalCone n m (formalUnit a) = formalUnit (prependPair a) := by
  simp [formalCone, formalUnit, Finsupp.sum_single_index]

theorem originalBoundary_formalRealize (n m : ℕ) (z : FormalChain n (m + 1)) :
    (chainComplexQ (universalTop n)).d (m + 1) m (formalRealize n (m + 1) z) =
      formalRealize n m (formalBoundary n m z) := by
  have h :
      ((chainComplexQ (universalTop n)).d (m + 1) m).hom.comp (formalRealize n (m + 1)) =
        (formalRealize n m).comp (formalBoundary n m) := by
    apply formalMap_ext
    intro a
    simp only [LinearMap.comp_apply, formalRealize_unit, originalUnitBoundary,
      formalBoundary_unit, map_sum, map_zsmul, realizePair_select, formalFace]
  exact congrArg
    (fun f : FormalChain n (m + 1) →ₗ[ℚ] (chainComplexQ (universalTop n)).X m => f z) h

private theorem formalFace_prepend_zero {n m : ℕ} (a : OrdinalPair n m) :
    formalFace 0 (prependPair a) = a := by
  apply Prod.ext <;> simp only [formalFace, prependPair, prependLeast_face_zero]

private theorem formalFace_prepend_succ {n m : ℕ} (a : OrdinalPair n (m + 1))
    (i : Fin (m + 2)) :
    formalFace i.succ (prependPair a) = prependPair (formalFace i a) := by
  apply Prod.ext <;> simp only [formalFace, prependPair, prependLeast_face_succ]

theorem formalBoundary_cone_succ (n m : ℕ) (z : FormalChain n (m + 1)) :
    formalBoundary n (m + 1) (formalCone n (m + 1) z) =
      z - formalCone n m (formalBoundary n m z) := by
  have h : (formalBoundary n (m + 1)).comp (formalCone n (m + 1)) =
      LinearMap.id - (formalCone n m).comp (formalBoundary n m) := by
    apply formalMap_ext
    intro a
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      formalCone_unit, formalBoundary_unit, map_sum, map_zsmul]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_zsmul, formalFace_prepend_zero,
      formalFace_prepend_succ, Fin.val_succ, pow_succ, mul_neg_one, neg_zsmul]
    rw [Finset.sum_neg_distrib, sub_eq_add_neg]
  exact congrArg (fun f : FormalChain n (m + 1) →ₗ[ℚ] FormalChain n (m + 1) => f z) h

#print axioms formalRealize_injective
#print axioms originalBoundary_formalRealize
#print axioms formalBoundary_cone_succ

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.UniversalProduct
