import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentActualComplexChains
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients

section CokernelSquare
variable {V : Type*} [Category V] [HasZeroMorphisms V]
variable {A B A' B' : V}
variable (f : A ⟶ B) (g : A' ⟶ B') [HasCokernel f] [HasCokernel g]
variable (L : A ≅ A') (R : B ≅ B') (w : f ≫ R.hom = L.hom ≫ g)

include w in
private theorem cokernelSquareInv : g ≫ R.inv = L.inv ≫ f := by
  apply (cancel_mono R.hom).mp
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rw [w,←Category.assoc,Iso.inv_hom_id,Category.id_comp]

private theorem tensorCokernelMap_π {X Y X' Y' : V} (a : X ⟶ Y) (b : X' ⟶ Y')
    [HasCokernel a] [HasCokernel b] (p : X ⟶ X') (q : Y ⟶ Y') (h : a ≫ q = p ≫ b) :
    cokernel.π a ≫ cokernel.map a b p q h = q ≫ cokernel.π b := by
  simp [cokernel.map]

def tensorCokernelSquare : cokernel f ≅ cokernel g where
  hom := cokernel.map f g L.hom R.hom w
  inv := cokernel.map g f L.inv R.inv (cokernelSquareInv f g L R w)
  hom_inv_id := by
    apply (cancel_epi (cokernel.π f)).mp
    rw [←Category.assoc,tensorCokernelMap_π,Category.assoc,tensorCokernelMap_π,
      ←Category.assoc,Iso.hom_inv_id,Category.id_comp,Category.comp_id]
  inv_hom_id := by
    apply (cancel_epi (cokernel.π g)).mp
    rw [←Category.assoc,tensorCokernelMap_π,Category.assoc,tensorCokernelMap_π,
      ←Category.assoc,Iso.inv_hom_id,Category.id_comp,Category.comp_id]

@[reassoc (attr := simp)]
theorem tensorCokernelSquare_π : cokernel.π f ≫ (tensorCokernelSquare f g L R w).hom =
    R.hom ≫ cokernel.π g := by
  exact tensorCokernelMap_π f g L.hom R.hom w
end CokernelSquare

/-- The relative chain is the actual existing pair quotient. Its
chosen cokernel factorization retains the literal quotient projection. -/
def pairChainQuotient (P : SSetPair.{0}) (R : ModuleCat.{0} ℚ) :
    P.chainComplex R ≅ cokernel (SSet.chainComplexMap P.hom R) :=
  (P.isColimitCokernelCoforkChainComplex R).coconePointUniqueUpToIso
    (colimit.isColimit (parallelPair (SSet.chainComplexMap P.hom R) 0))

@[reassoc (attr := simp)]
theorem pairChainQuotient_π (P : SSetPair.{0}) (R : ModuleCat.{0} ℚ) :
    P.chainComplexπ R ≫ (pairChainQuotient P R).hom =
      cokernel.π (SSet.chainComplexMap P.hom R) := by
  exact (P.isColimitCokernelCoforkChainComplex R).comp_coconePointUniqueUpToIso_hom
    (colimit.isColimit (parallelPair (SSet.chainComplexMap P.hom R) 0)) WalkingParallelPair.one

def pairChainQuotientC (P : SSetPair.{0}) (R : ModuleCat.{0} ℂ) :
    P.chainComplex R ≅ cokernel (SSet.chainComplexMap P.hom R) :=
  (P.isColimitCokernelCoforkChainComplex R).coconePointUniqueUpToIso
    (colimit.isColimit (parallelPair (SSet.chainComplexMap P.hom R) 0))

@[reassoc (attr := simp)]
theorem pairChainQuotientC_π (P : SSetPair.{0}) (R : ModuleCat.{0} ℂ) :
    P.chainComplexπ R ≫ (pairChainQuotientC P R).hom =
      cokernel.π (SSet.chainComplexMap P.hom R) := by
  exact (P.isColimitCokernelCoforkChainComplex R).comp_coconePointUniqueUpToIso_hom
    (colimit.isColimit (parallelPair (SSet.chainComplexMap P.hom R) 0)) WalkingParallelPair.one

#print axioms tensorCokernelSquare_π
#print axioms pairChainQuotient_π
#print axioms pairChainQuotientC_π
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients
