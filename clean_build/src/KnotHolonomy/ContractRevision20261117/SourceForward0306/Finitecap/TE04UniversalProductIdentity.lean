import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.TE04UniversalProductShAWReadback

/-! Exact source-only CP009. Natural old composition, identity generator
readback and the only degree-zero finite shuffle, with no assumptions. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory Convexity
open scoped Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.UniversalProduct
open TE03.PureAW
open AD07.UniversalSingular
open KnotHolonomy.Topology.SingularLoopClass

def originalShAWMap (X Y : TopCat.{0}) :
    chainComplexQ (actualProduct X Y) ⟶ chainComplexQ (actualProduct X Y) :=
  actualAWChainMap X Y ≫ actualShuffleChainMap X Y

theorem originalShAWMap_natural_f {X Y X' Y' : TopCat.{0}}
    (f : X ⟶ X') (g : Y ⟶ Y') (n : ℕ) :
    (originalChainPush (actualProductMap f g)).f n ≫ (originalShAWMap X' Y').f n =
      (originalShAWMap X Y).f n ≫ (originalChainPush (actualProductMap f g)).f n := by
  let P := (originalChainPush (actualProductMap f g)).f n
  let A := (actualAWChainMap X Y).f n
  let A' := (actualAWChainMap X' Y').f n
  let H := (actualShuffleChainMap X Y).f n
  let H' := (actualShuffleChainMap X' Y').f n
  let T := originalTotalTensorPush f g n
  change P ≫ (A' ≫ H') = (A ≫ H) ≫ P
  have hAW : P ≫ A' = A ≫ T := awTotalMap_naturality f g n
  have hSh : H ≫ P = T ≫ H' := actualShuffleChainMap_chainPush f g n
  calc
    _ = (P ≫ A') ≫ H' := (Category.assoc P A' H').symm
    _ = (A ≫ T) ≫ H' := congrArg (fun F => F ≫ H') hAW
    _ = A ≫ (T ≫ H') := Category.assoc A T H'
    _ = A ≫ (H ≫ P) := congrArg (fun F => A ≫ F) hSh.symm
    _ = _ := (Category.assoc A H P).symm

private theorem pairProjectedOriginal (X Y : TopCat.{0}) {n : ℕ}
    (s : originalSimplex (actualProduct X Y) n) :
    pairOriginalSimplex X Y (mapOriginalSimplex (actualProductFst X Y) s)
      (mapOriginalSimplex (actualProductSnd X Y) s) = s := by
  apply (TopCat.toSSetObjEquiv (actualProduct X Y) (Opposite.op ⦋n⦌)).injective
  apply ContinuousMap.ext
  intro z
  rw [pairOriginalSimplex_coordinates]
  change
    ((TopCat.toSSetObjEquiv X (Opposite.op ⦋n⦌) (mapOriginalSimplex (actualProductFst X Y) s)) z,
      (TopCat.toSSetObjEquiv Y (Opposite.op ⦋n⦌) (mapOriginalSimplex (actualProductSnd X Y) s)) z) = _
  simp only [mapOriginalSimplex_coordinates_apply]
  rfl

theorem realizedCoordinatePair_universalIdentity (X Y : TopCat.{0}) (n : ℕ)
    (s : originalSimplex (actualProduct X Y) n) :
    mapOriginalSimplex (realizedCoordinatePair X Y n s)
      (realizePair (universalIdentityPair n)) = s := by
  let Z := standardTop n
  let a := mapOriginalSimplex (actualProductFst X Y) s
  let b := mapOriginalSimplex (actualProductSnd X Y) s
  let F : actualProduct Z Z ⟶ actualProduct X Y :=
    actualProductMap (realization X n a) (realization Y n b)
  have h0 : (realizePair (universalIdentityPair n) :
      originalSimplex (actualProduct Z Z) n) =
        pairOriginalSimplex Z Z (identitySimplex n) (identitySimplex n) :=
    realizeUniversalIdentityPair n
  let t : originalSimplex (actualProduct Z Z) n :=
    pairOriginalSimplex Z Z (identitySimplex n) (identitySimplex n)
  change mapOriginalSimplex F (realizePair (universalIdentityPair n)) = s
  refine (congrArg (mapOriginalSimplex F) h0).trans ?_
  refine Eq.trans ?_ (pairProjectedOriginal X Y s)
  change mapOriginalSimplex F t = pairOriginalSimplex X Y a b
  apply (TopCat.toSSetObjEquiv (actualProduct X Y) (Opposite.op ⦋n⦌)).injective
  apply ContinuousMap.ext
  intro z
  have hMap := mapOriginalSimplex_coordinates_apply F t z
  rw [hMap]
  have hz : (TopCat.toSSetObjEquiv (actualProduct Z Z) (Opposite.op ⦋n⦌) t) z = (z,z) := by
    change ((TopCat.toSSetObjEquiv (actualProduct Z Z) (Opposite.op ⦋n⦌))
      (pairOriginalSimplex Z Z (identitySimplex n) (identitySimplex n))) z = _
    rw [pairOriginalSimplex_coordinates]
    rfl
  rw [hz, pairOriginalSimplex_coordinates]
  rfl

theorem realizedCoordinatePair_universalSelf (n : ℕ) :
    realizedCoordinatePair (standardTop n) (standardTop n) n (realizePair (universalIdentityPair n)) =
      𝟙 (universalTop n) := by
  let Z := standardTop n
  let t : originalSimplex (actualProduct Z Z) n :=
    pairOriginalSimplex Z Z (identitySimplex n) (identitySimplex n)
  have ht : (realizePair (universalIdentityPair n) :
      originalSimplex (actualProduct Z Z) n) = t := realizeUniversalIdentityPair n
  let G : originalSimplex (actualProduct Z Z) n → (actualProduct Z Z ⟶ actualProduct Z Z) :=
    realizedCoordinatePair Z Z n
  change G (realizePair (universalIdentityPair n)) = 𝟙 (actualProduct Z Z)
  refine (congrArg G ht).trans ?_
  apply TopCat.ext
  intro z
  have hfst : mapOriginalSimplex (actualProductFst Z Z) t = identitySimplex n := by
    apply (TopCat.toSSetObjEquiv Z (Opposite.op ⦋n⦌)).injective
    apply ContinuousMap.ext
    intro w
    rw [mapOriginalSimplex_coordinates_apply]
    change ((TopCat.toSSetObjEquiv (actualProduct Z Z) (Opposite.op ⦋n⦌))
      (pairOriginalSimplex Z Z (identitySimplex n) (identitySimplex n)) w).1 = _
    rw [pairOriginalSimplex_coordinates] <;> rfl
  have hsnd : mapOriginalSimplex (actualProductSnd Z Z) t = identitySimplex n := by
    apply (TopCat.toSSetObjEquiv Z (Opposite.op ⦋n⦌)).injective
    apply ContinuousMap.ext
    intro w
    rw [mapOriginalSimplex_coordinates_apply]
    change ((TopCat.toSSetObjEquiv (actualProduct Z Z) (Opposite.op ⦋n⦌))
      (pairOriginalSimplex Z Z (identitySimplex n) (identitySimplex n)) w).2 = _
    rw [pairOriginalSimplex_coordinates] <;> rfl
  change (actualProductMap (realization Z n (mapOriginalSimplex (actualProductFst Z Z) t))
    (realization Z n (mapOriginalSimplex (actualProductSnd Z Z) t))) z = z
  rw [hfst, hsnd]
  cases z
  rfl

theorem formalUniversalShAW_zero :
    formalUniversalShAW 0 = formalUnit (universalIdentityPair 0) := by
  classical
  let b : Bidegree 0 := ⟨(0, 0), rfl⟩
  let w : ShuffleWord 0 0 := ⟨∅, by simp⟩
  have hb (a : Bidegree 0) : a = b := by
    apply Subtype.ext
    rcases a with ⟨⟨p, q⟩, hpq⟩
    change p + q = 0 at hpq
    exact Prod.ext (show p = 0 by omega) (show q = 0 by omega)
  have hw (v : ShuffleWord 0 0) : v = w := by
    apply Subtype.ext
    apply Finset.ext
    intro i
    exact Fin.elim0 i
  unfold formalUniversalShAW
  rw [Finset.sum_eq_single b]
  · change (∑ v : ShuffleWord 0 0, shuffleSign v • formalUnit (universalCutWord b v)) = _
    rw [Finset.sum_eq_single w]
    · have hword : universalCutWord b w = universalIdentityPair 0 := Subsingleton.elim _ _
      rw [hword]
      simp [w, shuffleSign, shuffleInversions]
    · intro a _ h; exact (h (hw a)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro a _ h; exact (h (hb a)).elim
  · intro h; exact (h (Finset.mem_univ _)).elim

#print axioms originalShAWMap_natural_f
#print axioms realizedCoordinatePair_universalIdentity
#print axioms realizedCoordinatePair_universalSelf
#print axioms formalUniversalShAW_zero

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.UniversalProduct
