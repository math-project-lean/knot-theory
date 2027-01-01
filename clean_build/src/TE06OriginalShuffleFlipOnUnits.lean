import TE06OriginalShuffleFlipWord
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.TE04UniversalProductRealization

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory Convexity
open scoped BigOperators Simplicial TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW TE04.UniversalProduct
open KnotHolonomy.Topology.SingularLoopClass

def originalFactorFlip (X Y : TopCat.{0}) : actualProduct X Y ⟶ actualProduct Y X :=
  TopCat.ofHom ⟨Prod.swap, continuous_snd.prodMk continuous_fst⟩

theorem originalFactorFlip_pair (X Y : TopCat.{0}) {n : ℕ}
    (a : originalSimplex X n) (b : originalSimplex Y n) :
    originalSimplexPush (originalFactorFlip X Y) (pairOriginalSimplex X Y a b) =
      pairOriginalSimplex Y X b a := by
  apply (TopCat.toSSetObjEquiv (actualProduct Y X) (Opposite.op ⦋n⦌)).injective
  apply ContinuousMap.ext
  intro z
  change TopCat.toSSetObjEquiv (actualProduct Y X) (Opposite.op ⦋n⦌)
    (mapOriginalSimplex (originalFactorFlip X Y) (pairOriginalSimplex X Y a b)) z = _
  rw [mapOriginalSimplex_coordinates_apply, pairOriginalSimplex_coordinates, pairOriginalSimplex_coordinates]
  rfl

private theorem selected_degree_transport (X : TopCat.{0}) {p r : ℕ}
    (h : p = r) (f : ⦋r⦌ ⟶ ⦋p⦌)
    (hf : ∀ j : Fin (r+1), (f.toOrderHom j).val = j.val)
    (s : originalSimplex X p) :
    selectedSimplex X s f = cast (congrArg (originalSimplex X) h) s := by
  subst r
  have he : f = 𝟙 ⦋p⦌ := by
    apply SimplexCategory.Hom.ext
    ext j
    exact hf j
  subst f
  change (TopCat.toSSet.obj X).map (𝟙 (Opposite.op ⦋p⦌)) s = s
  simp

theorem originalFactorFlip_shuffle_term (X Y : TopCat.{0}) {p q : ℕ}
    (a : originalSimplex X p) (b : originalSimplex Y q) (w : ShuffleWord p q) :
    originalSimplexPush (originalFactorFlip X Y) (shuffleSimplex X Y a b w) =
      cast (congrArg (originalSimplex (actualProduct Y X)) (Nat.add_comm q p))
        (shuffleSimplex Y X b a (originalSwappedWord w)) := by
  rw [← selected_degree_transport (actualProduct Y X) (Nat.add_comm q p)
    (originalSwapDegree p q) (fun _ => rfl)]
  rw [shuffleSimplex_select, originalSwappedWord_left, originalSwappedWord_right]
  unfold shuffleSimplex
  exact originalFactorFlip_pair X Y _ _

def originalChainDegreeCast (X : TopCat.{0}) {p r : ℕ} (h : p = r) :
    (chainComplexQ X).X p ≃ₗ[ℚ] (chainComplexQ X).X r := by
  subst r
  exact LinearEquiv.refl _ _

theorem originalChainDegreeCast_unit (X : TopCat.{0}) {p r : ℕ} (h : p = r)
    (s : originalSimplex X p) :
    originalChainDegreeCast X h (originalUnit X s) =
      originalUnit X (cast (congrArg (originalSimplex X) h) s) := by
  subst r
  rfl

private theorem square_sign (n : ℕ) : ((-1 : ℤ)^n)*((-1 : ℤ)^n) = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

theorem originalFactorFlip_shuffleAtUnits (X Y : TopCat.{0}) {p q : ℕ}
    (a : originalSimplex X p) (b : originalSimplex Y q) :
    (originalChainPush (originalFactorFlip X Y)).f (p+q) (shuffleAtUnits X Y a b) =
      ((-1 : ℤ)^(p*q)) • originalChainDegreeCast (actualProduct Y X) (Nat.add_comm q p)
        (shuffleAtUnits Y X b a) := by
  classical
  unfold shuffleAtUnits
  simp only [map_sum, map_zsmul, Finset.smul_sum]
  let e := originalSwapWordEquiv p q
  let F : ShuffleWord q p → (chainComplexQ (actualProduct Y X)).X (p+q) :=
    fun w => ((-1 : ℤ)^(p*q)) • shuffleSign w • originalUnit (actualProduct Y X)
      (cast (congrArg (originalSimplex (actualProduct Y X)) (Nat.add_comm q p))
        (shuffleSimplex Y X b a w))
  calc
    _ = ∑ w : ShuffleWord p q, F (e w) := by
      apply Finset.sum_congr rfl
      intro w _
      change shuffleSign w • (originalChainPush (originalFactorFlip X Y)).f (p+q)
        (originalUnit (actualProduct X Y) (shuffleSimplex X Y a b w)) =
        F (originalSwappedWord w)
      rw [originalChainPush_unit, originalFactorFlip_shuffle_term]
      dsimp only [F]
      rw [originalSwappedWord_sign, mul_smul, ← mul_smul ((-1 : ℤ)^(p*q))
        ((-1 : ℤ)^(p*q)), square_sign, one_zsmul]
    _ = ∑ w : ShuffleWord q p, F w := e.sum_comp F
    _ = _ := by
      apply Finset.sum_congr rfl
      intro w _
      change F w = ((-1 : ℤ)^(p*q)) • shuffleSign w •
        originalChainDegreeCast (actualProduct Y X) (Nat.add_comm q p)
          (originalUnit (actualProduct Y X) (shuffleSimplex Y X b a w))
      rw [originalChainDegreeCast_unit]

theorem actualShuffle_bidegree_flip_on_units (X Y : TopCat.{0}) {p q : ℕ}
    (a : originalSimplex X p) (b : originalSimplex Y q) :
    (originalChainPush (originalFactorFlip X Y)).f (p+q)
      ((actualShuffleChainMap X Y).f (p+q)
        (awTotalInclusion X Y (p+q) ⟨(p,q),rfl⟩ (originalUnit X a ⊗ₜ[ℚ] originalUnit Y b))) =
      ((-1 : ℤ)^(p*q)) • originalChainDegreeCast (actualProduct Y X) (Nat.add_comm q p)
        ((actualShuffleChainMap Y X).f (q+p)
          (awTotalInclusion Y X (q+p) ⟨(q,p),rfl⟩ (originalUnit Y b ⊗ₜ[ℚ] originalUnit X a))) := by
  rw [actualShuffleChainMap_original_units, actualShuffleChainMap_original_units]
  exact originalFactorFlip_shuffleAtUnits X Y a b

#print axioms originalFactorFlip_shuffle_term
#print axioms originalFactorFlip_shuffleAtUnits
#print axioms actualShuffle_bidegree_flip_on_units

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
