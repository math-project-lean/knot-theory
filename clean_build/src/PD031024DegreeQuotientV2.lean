import PD031024Joint
import Mathlib.Algebra.Homology.HomologicalComplexLimits
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024
open DG01 DG01.RationalCap
private abbrev pairEval (P : SSetPair.{0}) (k : ℕ) :=
  (evaluation (ModuleCat.{0} ℚ) (SSetPair.{0} ⥤ ChainComplex (ModuleCat.{0} ℚ) ℕ)).obj coeff ⋙
    (evaluation SSetPair.{0} (ChainComplex (ModuleCat.{0} ℚ) ℕ)).obj P ⋙
      HomologicalComplex.eval (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) k
private abbrev arrowLR := SSetPair.chainComplexFunctorLeftToRight (ModuleCat.{0} ℚ)
abbrev degreeπ (P : SSetPair.{0}) (k : ℕ) := (P.chainComplexπ coeff).f k
/-- The original actual simplicial pair degree cokernel, generalized from TopPair. -/
def degreeDesc (P : SSetPair.{0}) (k : ℕ) {V : ModuleCat.{0} ℚ}
    (L : (P.right.chainComplex coeff).X k ⟶ V)
    (hL : (SSet.chainComplexMap P.hom coeff).f k ≫ L = 0) : (P.chainComplex coeff).X k ⟶ V :=
  (PreservesCokernel.iso (pairEval P k) arrowLR).hom ≫ cokernel.desc _ L hL

theorem degreeDesc_π (P : SSetPair.{0}) (k : ℕ) {V : ModuleCat.{0} ℚ}
    (L : (P.right.chainComplex coeff).X k ⟶ V)
    (hL : (SSet.chainComplexMap P.hom coeff).f k ≫ L = 0) :
    degreeπ P k ≫ degreeDesc P k L hL = L := by
  let G := pairEval P k
  have h : G.map (cokernel.π arrowLR) ≫ (PreservesCokernel.iso G arrowLR).hom =
      cokernel.π (G.map arrowLR) := by
    apply (cancel_mono (PreservesCokernel.iso G arrowLR).inv).mp
    simp [PreservesCokernel.iso_inv]
  change G.map (cokernel.π arrowLR) ≫ (PreservesCokernel.iso G arrowLR).hom ≫ _ = L
  rw [←Category.assoc,h]
  exact cokernel.π_desc _ _ _

instance degreeπ_epi (P : SSetPair.{0}) (k : ℕ) : Epi (degreeπ P k) := by
  change Epi ((pairEval P k).map (cokernel.π arrowLR))
  infer_instance

theorem degreeDesc_unique (P : SSetPair.{0}) (k : ℕ) {V : ModuleCat.{0} ℚ}
    (L : (P.right.chainComplex coeff).X k ⟶ V)
    (hL : (SSet.chainComplexMap P.hom coeff).f k ≫ L = 0)
    (F : (P.chainComplex coeff).X k ⟶ V) (hF : degreeπ P k ≫ F = L) :
    F = degreeDesc P k L hL := by
  apply (cancel_epi (degreeπ P k)).mp
  exact hF.trans (degreeDesc_π P k L hL).symm
#print axioms degreeDesc_π
#print axioms degreeDesc_unique
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024
