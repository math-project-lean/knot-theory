import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01CompatibleRelativeCap
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01.RationalCap
abbrev relQ (P : TopPair.{0}) := (TopPair.toSSetPair.obj P).chainComplex coeff

theorem pairπ_boundary (P : TopPair.{0}) (i j : ℕ) :
    (awQChains P.right).d i j ≫ pairπ P j = pairπ P i ≫ (relQ P).d i j :=
  (((TopPair.toSSetPair.obj P).chainComplexπ coeff).comm i j).symm
theorem relLeibniz21 (P : TopPair.{0}) (A : (relQ P).X 2 ⟶ coeff) :
    (relQ P).d 4 3 ≫ relativeAWChains P 2 1 A =
    relativeAWChains P 3 1 ((relQ P).d 3 2 ≫ A) +
      (relativeAWChains P 2 2 A ≫ (awQChains P.right).d 2 1) := by
  letI := pairπ_epi P 4
  apply (cancel_epi (pairπ P 4)).mp
  rw [←Category.assoc (pairπ P 4) ((relQ P).d 4 3),←pairπ_boundary P 4 3,Category.assoc,relativeAWChains_π P 2 1 A]
  rw [Preadditive.comp_add,relativeAWChains_π P 3 1 _,←Category.assoc (pairπ P 4) (relativeAWChains P 2 2 A),relativeAWChains_π P 2 2 A]
  have h : (awQChains P.right).d 3 2 ≫ pairπ P 2 ≫ A = pairπ P 3 ≫ (relQ P).d 3 2 ≫ A := by
    simpa only [Category.assoc] using congrArg (fun t => t ≫ A) (pairπ_boundary P 3 2)
  rw [awLeibniz21,h]

theorem relLeibniz22 (P : TopPair.{0}) (A : (relQ P).X 2 ⟶ coeff) :
    (relQ P).d 5 4 ≫ relativeAWChains P 2 2 A =
    relativeAWChains P 3 2 ((relQ P).d 3 2 ≫ A) +
      (relativeAWChains P 2 3 A ≫ (awQChains P.right).d 3 2) := by
  letI := pairπ_epi P 5
  apply (cancel_epi (pairπ P 5)).mp
  rw [←Category.assoc (pairπ P 5) ((relQ P).d 5 4),←pairπ_boundary P 5 4,Category.assoc,relativeAWChains_π P 2 2 A]
  rw [Preadditive.comp_add,relativeAWChains_π P 3 2 _,←Category.assoc (pairπ P 5) (relativeAWChains P 2 3 A),relativeAWChains_π P 2 3 A]
  have h : (awQChains P.right).d 3 2 ≫ pairπ P 2 ≫ A = pairπ P 3 ≫ (relQ P).d 3 2 ≫ A := by
    simpa only [Category.assoc] using congrArg (fun t => t ≫ A) (pairπ_boundary P 3 2)
  rw [awLeibniz22,h]

theorem relLeibniz12 (P : TopPair.{0}) (A : (relQ P).X 1 ⟶ coeff) :
    (relQ P).d 4 3 ≫ relativeAWChains P 1 2 A =
    relativeAWChains P 2 2 ((relQ P).d 2 1 ≫ A) -
      (relativeAWChains P 1 3 A ≫ (awQChains P.right).d 3 2) := by
  letI := pairπ_epi P 4
  apply (cancel_epi (pairπ P 4)).mp
  rw [←Category.assoc (pairπ P 4) ((relQ P).d 4 3),←pairπ_boundary P 4 3,Category.assoc,relativeAWChains_π P 1 2 A]
  rw [Preadditive.comp_sub,relativeAWChains_π P 2 2 _,←Category.assoc (pairπ P 4) (relativeAWChains P 1 3 A),relativeAWChains_π P 1 3 A]
  have h : (awQChains P.right).d 2 1 ≫ pairπ P 1 ≫ A = pairπ P 2 ≫ (relQ P).d 2 1 ≫ A := by
    simpa only [Category.assoc] using congrArg (fun t => t ≫ A) (pairπ_boundary P 2 1)
  rw [awLeibniz12,h]

#print axioms relLeibniz21
#print axioms relLeibniz22
#print axioms relLeibniz12
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01.RationalCap
