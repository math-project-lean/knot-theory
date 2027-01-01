import P040DG06LocalCubeCap

/-! The exact original 4+4 graded cap map reads back its actual middle
chain map on homology representatives. No homology cap is redefined. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06
open DG01 DG01.RationalCap PD03Reentry1024

variable (C D : ChainComplex (ModuleCat.{0} ℚ) ℕ)
    (L : ∀ q, C.X (4+q) ⟶ D.X q)
    (hL : ∀ q, L (q+1) ≫ D.d (q+1) q = ((-1:ℤ)^4) • (C.d (4+q+1) (4+q) ≫ L q))

def graded44CyclesMap : C.cycles 8 ⟶ D.cycles 4 :=
  (C.cyclesIsoSc' 9 8 7 (by simp) (by simp)).hom ≫
    ShortComplex.cyclesMap (gradedPositiveShortMap C D 4 L hL 3) ≫
      (D.cyclesIsoSc' 5 4 3 (by simp) (by simp)).inv

theorem graded44CyclesMap_iCycles :
    graded44CyclesMap C D L hL ≫ D.iCycles 4 = C.iCycles 8 ≫ L 4 := by
  unfold graded44CyclesMap
  simp only [Category.assoc,HomologicalComplex.cyclesIsoSc'_inv_iCycles,
    ShortComplex.cyclesMap_i]
  change (C.cyclesIsoSc' 9 8 7 (by simp) (by simp)).hom ≫
    (C.sc' 9 8 7).iCycles ≫ L 4 = _
  rw [←Category.assoc,HomologicalComplex.cyclesIsoSc'_hom_iCycles]

theorem graded44_homologyπ :
    C.homologyπ 8 ≫ gradedPositiveHomologyMap C D 4 L hL 3 =
      graded44CyclesMap C D L hL ≫ D.homologyπ 4 := by
  unfold gradedPositiveHomologyMap graded44CyclesMap
  simp only [Category.assoc,HomologicalComplex.π_homologyIsoSc'_hom_assoc,
    ShortComplex.homologyπ_naturality_assoc,HomologicalComplex.π_homologyIsoSc'_inv]

include hL in
theorem graded44_output_closed (z : C.cycles 8) :
    (D.d 4 3).hom ((L 4).hom ((C.iCycles 8).hom z)) = 0 := by
  have h := ConcreteCategory.congr_hom (graded44CyclesMap_iCycles C D L hL) z
  change (D.iCycles 4).hom ((graded44CyclesMap C D L hL).hom z) =
    (L 4).hom ((C.iCycles 8).hom z) at h
  rw [←h]
  exact ConcreteCategory.congr_hom (D.iCycles_d 4 3) ((graded44CyclesMap C D L hL).hom z)

/-- Element-level readback for the exact existing original graded map. -/
theorem graded44_homologyMap_readback (z : C.cycles 8) :
    (gradedPositiveHomologyMap C D 4 L hL 3).hom ((C.homologyπ 8).hom z) =
      (D.homologyπ 4).hom (D.moduleCatCyclesMk
        ((L 4).hom ((C.iCycles 8).hom z)) 3 (by simp)
        (graded44_output_closed C D L hL z)) := by
  have hz : (graded44CyclesMap C D L hL).hom z =
      D.moduleCatCyclesMk ((L 4).hom ((C.iCycles 8).hom z)) 3 (by simp)
        (graded44_output_closed C D L hL z) := by
    apply D.moduleCat_iCycles_injective 4
    rw [HomologicalComplex.iCycles_moduleCatCyclesMk]
    exact ConcreteCategory.congr_hom (graded44CyclesMap_iCycles C D L hL) z
  have h := ConcreteCategory.congr_hom (graded44_homologyπ C D L hL) z
  change (gradedPositiveHomologyMap C D 4 L hL 3).hom ((C.homologyπ 8).hom z) =
    (D.homologyπ 4).hom ((graded44CyclesMap C D L hL).hom z) at h
  rw [hz] at h
  exact h

/-- Specialized actual cap readback, with the actual relative support
quotients and the original SC20/PD01/PD02 operations. -/
theorem smallHomologyCap44_readback (Y : TopCat.{0}) (A B : Set Y)
    (τ : ((TopPair.toSSetPair.obj (PD03Reentry1024.subsetPair Y A)).chainComplex coeff).X 4 ⟶ coeff)
    (hτ : ((TopPair.toSSetPair.obj (PD03Reentry1024.subsetPair Y A)).chainComplex coeff).d 5 4 ≫ τ = 0)
    (z : ((PD03Reentry1024.unionSmallPair Y A B).chainComplex coeff).cycles 8) :
    (smallHomologyCap Y A B SC20.actual PD01Data.actual PD02Data.actual 4 τ hτ 4).hom
      ((((PD03Reentry1024.unionSmallPair Y A B).chainComplex coeff).homologyπ 8).hom z) =
    (((TopPair.toSSetPair.obj (PD03Reentry1024.subsetPair Y B)).chainComplex coeff).homologyπ 4).hom
      (((TopPair.toSSetPair.obj (PD03Reentry1024.subsetPair Y B)).chainComplex coeff).moduleCatCyclesMk
        ((unionCap Y A B SC20.actual PD01Data.actual PD02Data.actual 4 4 τ).hom
          ((((PD03Reentry1024.unionSmallPair Y A B).chainComplex coeff).iCycles 8).hom z))
        3 (by simp)
        (graded44_output_closed
          ((PD03Reentry1024.unionSmallPair Y A B).chainComplex coeff)
          ((TopPair.toSSetPair.obj (PD03Reentry1024.subsetPair Y B)).chainComplex coeff)
          (fun q => unionCap Y A B SC20.actual PD01Data.actual PD02Data.actual 4 q τ)
          (fun q => unionCap_boundary Y A B SC20.actual PD01Data.actual PD02Data.actual 4 q τ hτ) z)) :=
  graded44_homologyMap_readback _ _ _ _ z

#print axioms graded44_homologyMap_readback
#print axioms smallHomologyCap44_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06
