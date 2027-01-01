import AD05_T_1059.ActualTotalToSmall
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051
variable {Y : Type} [TopologicalSpace Y] (K : (Singular (Y:=Y)).Subcomplex)
variable {ι : Type} [LinearOrder ι] [WellFoundedLT ι] (U : ι → Set Y)
/-- A degreewise section, not claimed to commute with the vertical differential. -/
def actualTotalSection (N : ℕ) : (chains (smallSpecies K U)).X N →ₗ[ℚ] actualTotal K U N :=
 (LinearMap.single ℚ (fun a : actualDiagonal N => actualOrderedRow K U (a.val.1+1) a.val.2)
  (actualDiagonalZero N)).comp (actualSmallSection K U N).hom
theorem actual_total_section_readback (N : ℕ) (c : (chains (smallSpecies K U)).X N) :
 actualTotalE K U N (actualTotalSection K U N c) = c := by
 change (actualTotalAugmentation K U N).hom
  (Pi.single (M:=fun a : actualDiagonal N => actualOrderedRow K U (a.val.1+1) a.val.2) (actualDiagonalZero N) ((actualSmallSection K U N).hom c) (actualDiagonalZero N)) = c
 exact (congrArg (actualTotalAugmentation K U N).hom
  (Pi.single_eq_same (M:=fun a : actualDiagonal N => actualOrderedRow K U (a.val.1+1) a.val.2)
   (actualDiagonalZero N) ((actualSmallSection K U N).hom c))).trans
  (ConcreteCategory.congr_hom (actual_small_section K U N) c)
theorem actual_original_small_simplex_receiver {N : ℕ}
 (s : (smallSpecies K U).toSSet.obj (Opposite.op ⦋N⦌)) (r : rationalCoeff) :
 ((actualTotalToSmall K U).f N).hom
  (actualTotalSection K U N (((smallSpecies K U).toSSet.ιChainComplex (R:=rationalCoeff) s).hom r)) =
 (((smallSpecies K U).toSSet.ιChainComplex (R:=rationalCoeff) s).hom r) :=
 actual_total_section_readback K U N _
#print axioms actualTotalSection
#print axioms actual_total_section_readback
#print axioms actual_original_small_simplex_receiver
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
