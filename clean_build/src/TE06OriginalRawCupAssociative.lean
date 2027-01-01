import TE06OriginalRawCupLeibniz

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory Convexity
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW TE04.UniversalProduct
open KnotHolonomy.Topology.SingularLoopClass

theorem originalRawCupAt_generator (X : TopCat.{0}) (r : ℕ) (c : Bidegree r)
    (a : RationalFunctional X c.1.1) (b : RationalFunctional X c.1.2) (s : originalSimplex X r) :
    originalRawCupAt X r c a b (originalUnit X s) =
      a (originalUnit X (selectedSimplex X s (awFrontInGrade c.1.1 c.1.2 c.property))) *
      b (originalUnit X (selectedSimplex X s (awBackInGrade c.1.1 c.1.2 c.property))) := by
  rcases c with ⟨⟨p,q⟩,hc⟩
  change p+q=r at hc
  subst r
  exact originalRawCup_generator X p q a b s

private theorem aw_three_first (p q r : ℕ) :
    awFront p q ≫ awFrontInGrade (p+q) r rfl =
      awFrontInGrade p (q+r) (Nat.add_assoc p q r).symm := by
  apply SimplexCategory.Hom.ext
  ext j
  rfl

private theorem aw_three_middle (p q r : ℕ) :
    awBack p q ≫ awFrontInGrade (p+q) r rfl =
      awFront q r ≫ awBackInGrade p (q+r) (Nat.add_assoc p q r).symm := by
  apply SimplexCategory.Hom.ext
  ext j
  rfl

private theorem aw_three_last (p q r : ℕ) :
    awBackInGrade (p+q) r rfl =
      awBack q r ≫ awBackInGrade p (q+r) (Nat.add_assoc p q r).symm := by
  apply SimplexCategory.Hom.ext
  ext j
  change p+q+j.val = p+(q+j.val)
  exact Nat.add_assoc p q j.val

theorem originalRawCup_associative (X : TopCat.{0}) (p q r : ℕ)
    (a : RationalFunctional X p) (b : RationalFunctional X q) (c : RationalFunctional X r) :
    originalRawCupAt X (p+q+r) ⟨(p+q,r),rfl⟩ (originalRawCupFunctional X p q a b) c =
      originalRawCupAt X (p+q+r) ⟨(p,q+r),(Nat.add_assoc p q r).symm⟩
        a (originalRawCupFunctional X q r b c) := by
  let P := originalRawCupAt X (p+q+r) ⟨(p+q,r),rfl⟩ (originalRawCupFunctional X p q a b) c
  let Q := originalRawCupAt X (p+q+r) ⟨(p,q+r),(Nat.add_assoc p q r).symm⟩ a
    (originalRawCupFunctional X q r b c)
  have h : (ModuleCat.ofHom P : (chainComplexQ X).X (p+q+r) ⟶ ModuleCat.of ℚ ℚ) =
      ModuleCat.ofHom Q := by
    apply shuffleOriginalChainHom_ext_units
    intro s
    change P (originalUnit X s) = Q (originalUnit X s)
    dsimp only [P,Q]
    rw [originalRawCupAt_generator, originalRawCupAt_generator]
    change originalRawCupFunctional X p q a b
        (originalUnit X (selectedSimplex X s (awFrontInGrade (p+q) r rfl))) *
        c (originalUnit X (selectedSimplex X s (awBackInGrade (p+q) r rfl))) =
      a (originalUnit X (selectedSimplex X s (awFrontInGrade p (q+r) (Nat.add_assoc p q r).symm))) *
        originalRawCupFunctional X q r b c
          (originalUnit X (selectedSimplex X s (awBackInGrade p (q+r) (Nat.add_assoc p q r).symm)))
    rw [originalRawCup_generator, originalRawCup_generator]
    simp only [selectedSimplex_comp, aw_three_first, aw_three_middle, aw_three_last, mul_assoc]
  exact congrArg (fun U : (chainComplexQ X).X (p+q+r) ⟶ ModuleCat.of ℚ ℚ => U.hom) h

#print axioms originalRawCupAt_generator
#print axioms originalRawCup_associative

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
