import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD09RationalUCT

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open CategoryTheory.ShortComplex

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD09

private theorem opposite_homologyπ (S : ShortComplex (ModuleCat.{0} ℚ)) :
    S.op.homologyπ ≫ S.homologyOpIso.hom =
      S.cyclesOpIso.hom ≫ S.homologyι.op := by
  dsimp only [ShortComplex.homologyOpIso, Iso.trans_hom, Iso.symm_hom, Iso.op_hom]
  rw [ShortComplex.homologyπ_comp_leftHomologyIso_inv_assoc]
  change S.op.leftHomologyπ ≫ S.rightHomologyData.op.leftHomologyIso.hom ≫
      S.rightHomologyIso.inv.op = _
  rw [LeftHomologyData.leftHomologyπ_comp_leftHomologyIso_hom_assoc]
  rfl

private theorem opposite_homologyι (S : ShortComplex (ModuleCat.{0} ℚ)) :
    S.homologyOpIso.hom ≫ S.homologyπ.op =
      S.op.homologyι ≫ S.opcyclesOpIso.hom := by
  apply (cancel_epi S.op.homologyπ).mp
  rw [← Category.assoc, opposite_homologyπ]
  simp only [Category.assoc, ← op_comp, ShortComplex.homology_π_ι]
  rw [op_comp]
  rw [← Category.assoc, ← Category.assoc]
  have hc : S.cyclesOpIso.hom ≫ S.pOpcycles.op = S.op.iCycles := by
    rw [← S.cyclesOpIso_inv_op_iCycles, Iso.hom_inv_id_assoc]
  rw [hc, Category.assoc, ShortComplex.homology_π_ι_assoc,
    ShortComplex.op_pOpcycles_opcyclesOpIso_hom]


private theorem rationalDual_homologyπ (S : ShortComplex (ModuleCat.{0} ℚ)) :
    letI : rationalDual.PreservesHomology := rationalDual_preservesHomology
    (S.map rationalDual).homologyπ ≫ (S.mapHomologyIso rationalDual).hom =
      (S.mapCyclesIso rationalDual).hom ≫ rationalDual.map S.homologyπ := by
  letI : rationalDual.PreservesHomology := rationalDual_preservesHomology
  rw [S.leftHomologyData.mapHomologyIso_eq rationalDual]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
    LeftHomologyData.homologyπ_comp_homologyIso_hom_assoc,
    LeftHomologyData.homologyIso_leftHomologyData, Iso.symm_inv]
  change (S.mapCyclesIso rationalDual).hom ≫
    rationalDual.map S.leftHomologyπ ≫ rationalDual.map S.leftHomologyIso.hom = _
  rw [← rationalDual.map_comp]
  rfl

private theorem rationalUCT_quotient_square_op (S : ShortComplex (ModuleCat.{0} ℚ)) :
    letI : rationalDual.PreservesHomology := rationalDual_preservesHomology
    rationalDual.map S.homologyπ ≫ (S.mapHomologyIso rationalDual).inv ≫
      (S.map rationalDual).unop.homologyOpIso.hom ≫
        (S.map rationalDual).unop.homologyπ.op =
    rationalDual.map S.iCycles ≫ (S.map rationalDual).unop.iCycles.op := by
  letI : rationalDual.PreservesHomology := rationalDual_preservesHomology
  rw [opposite_homologyι]
  have hmap : rationalDual.map S.homologyπ ≫ (S.mapHomologyIso rationalDual).inv =
      (S.mapCyclesIso rationalDual).inv ≫ (S.map rationalDual).homologyπ := by
    rw [← cancel_epi (S.mapCyclesIso rationalDual).hom,
      ← Category.assoc, ← rationalDual_homologyπ S]
    simp
  rw [← Category.assoc, ← Category.assoc, hmap]
  rw [Category.assoc, Category.assoc]
  erw [ShortComplex.homology_π_ι_assoc]
  have hi : (S.mapCyclesIso rationalDual).inv ≫ (S.map rationalDual).iCycles =
      rationalDual.map S.iCycles := by
    rw [← ShortComplex.mapCyclesIso_hom_iCycles, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, ← Category.assoc, hi, Category.assoc]
  erw [ShortComplex.op_pOpcycles_opcyclesOpIso_hom]


/-- The canonical homology/opposite-functor UCT evaluates the original
cohomology and homology quotient classes by literal cochain evaluation. -/
theorem rationalUCTIso_evaluation (K : ChainComplex (ModuleCat.{0} ℚ) ℕ) (q : ℕ)
    (a : (K.linearYonedaObj ℚ DG01.coeff).cycles q) (z : K.cycles q) :
    (((rationalUCTIso K q).hom.hom
        (((K.linearYonedaObj ℚ DG01.coeff).homologyπ q).hom a)).hom
      ((K.homologyπ q).hom z)) =
      (((K.linearYonedaObj ℚ DG01.coeff).iCycles q).hom a).hom
        ((K.iCycles q).hom z) := by
  letI : rationalDual.PreservesHomology := rationalDual_preservesHomology
  have h := congrArg Quiver.Hom.unop (rationalUCT_quotient_square_op (K.sc q))
  simp only [unop_comp, Quiver.Hom.unop_op, Category.assoc] at h
  change (K.linearYonedaObj ℚ DG01.coeff).homologyπ q ≫
      (rationalUCTIso K q).hom ≫ (rationalDual.map (K.homologyπ q)).unop =
    (K.linearYonedaObj ℚ DG01.coeff).iCycles q ≫
      (rationalDual.map (K.iCycles q)).unop at h
  exact ConcreteCategory.congr_hom (ConcreteCategory.congr_hom h a) z

/-- Rational scalar readback, removing only the retained coefficient ULift. -/
theorem rationalUCT_evaluation (K : ChainComplex (ModuleCat.{0} ℚ) ℕ) (q : ℕ)
    (a : (K.linearYonedaObj ℚ DG01.coeff).cycles q) (z : K.cycles q) :
    rationalUCT K q (((K.linearYonedaObj ℚ DG01.coeff).homologyπ q).hom a)
      ((K.homologyπ q).hom z) =
      ((((K.linearYonedaObj ℚ DG01.coeff).iCycles q).hom a).hom
        ((K.iCycles q).hom z)).down := by
  exact congrArg ULift.down (rationalUCTIso_evaluation K q a z)

/-- Actual cocycle and cycle representative form of the same UCT.
At q = 2 the equations below are the original d(2,3) = 0 and d(2,1) = 0. -/
theorem rationalUCT_on_representatives
    (K : ChainComplex (ModuleCat.{0} ℚ) ℕ) (q : ℕ)
    (a : (K.linearYonedaObj ℚ DG01.coeff).X q)
    (ha : ((K.linearYonedaObj ℚ DG01.coeff).d q ((ComplexShape.up ℕ).next q)).hom a = 0)
    (z : K.X q) (hz : (K.d q ((ComplexShape.down ℕ).next q)).hom z = 0) :
    rationalUCT K q
      (((K.linearYonedaObj ℚ DG01.coeff).homologyπ q).hom
        ((K.linearYonedaObj ℚ DG01.coeff).moduleCatCyclesMk a _ rfl ha))
      ((K.homologyπ q).hom (K.moduleCatCyclesMk z _ rfl hz)) = (a.hom z).down := by
  simpa only [HomologicalComplex.iCycles_moduleCatCyclesMk] using
    rationalUCT_evaluation K q
      ((K.linearYonedaObj ℚ DG01.coeff).moduleCatCyclesMk a _ rfl ha)
      (K.moduleCatCyclesMk z _ rfl hz)

#print axioms rationalUCTIso_evaluation
#print axioms rationalUCT_evaluation
#print axioms rationalUCT_on_representatives
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD09
