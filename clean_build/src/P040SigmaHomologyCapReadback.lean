import P040SigmaLocalCubeCap

/-! The exact original 2+2 graded cap map reads back its actual middle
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040SigmaModel
open DG01 DG01.RationalCap PD03Reentry1024

variable (C D : ChainComplex (ModuleCat.{0} ℚ) ℕ)
    (L : ∀ q, C.X (2+q) ⟶ D.X q)
    (hL : ∀ q, L (q+1) ≫ D.d (q+1) q = ((-1:ℤ)^2) • (C.d (2+q+1) (2+q) ≫ L q))

def graded22CyclesMap : C.cycles 4 ⟶ D.cycles 2 :=
  (C.cyclesIsoSc' 5 4 3 (by simp) (by simp)).hom ≫
    ShortComplex.cyclesMap (gradedPositiveShortMap C D 2 L hL 1) ≫
      (D.cyclesIsoSc' 3 2 1 (by simp) (by simp)).inv

theorem graded22CyclesMap_iCycles :
    graded22CyclesMap C D L hL ≫ D.iCycles 2 = C.iCycles 4 ≫ L 2 := by
  unfold graded22CyclesMap
  simp only [Category.assoc,HomologicalComplex.cyclesIsoSc'_inv_iCycles,
    ShortComplex.cyclesMap_i]
  change (C.cyclesIsoSc' 5 4 3 (by simp) (by simp)).hom ≫
    (C.sc' 5 4 3).iCycles ≫ L 2 = _
  rw [←Category.assoc,HomologicalComplex.cyclesIsoSc'_hom_iCycles]

theorem graded22_homologyπ :
    C.homologyπ 4 ≫ gradedPositiveHomologyMap C D 2 L hL 1 =
      graded22CyclesMap C D L hL ≫ D.homologyπ 2 := by
  unfold gradedPositiveHomologyMap graded22CyclesMap
  simp only [Category.assoc,HomologicalComplex.π_homologyIsoSc'_hom_assoc,
    ShortComplex.homologyπ_naturality_assoc,HomologicalComplex.π_homologyIsoSc'_inv]

include hL in
theorem graded22_output_closed (z : C.cycles 4) :
    (D.d 2 1).hom ((L 2).hom ((C.iCycles 4).hom z)) = 0 := by
  have h := ConcreteCategory.congr_hom (graded22CyclesMap_iCycles C D L hL) z
  change (D.iCycles 2).hom ((graded22CyclesMap C D L hL).hom z) =
    (L 2).hom ((C.iCycles 4).hom z) at h
  rw [←h]
  exact ConcreteCategory.congr_hom (D.iCycles_d 2 1) ((graded22CyclesMap C D L hL).hom z)

/-- Element-level readback for the exact existing original graded map. -/
theorem graded22_homologyMap_readback (z : C.cycles 4) :
    (gradedPositiveHomologyMap C D 2 L hL 1).hom ((C.homologyπ 4).hom z) =
      (D.homologyπ 2).hom (D.moduleCatCyclesMk
        ((L 2).hom ((C.iCycles 4).hom z)) 1 (by simp)
        (graded22_output_closed C D L hL z)) := by
  have hz : (graded22CyclesMap C D L hL).hom z =
      D.moduleCatCyclesMk ((L 2).hom ((C.iCycles 4).hom z)) 1 (by simp)
        (graded22_output_closed C D L hL z) := by
    apply D.moduleCat_iCycles_injective 2
    rw [HomologicalComplex.iCycles_moduleCatCyclesMk]
    exact ConcreteCategory.congr_hom (graded22CyclesMap_iCycles C D L hL) z
  have h := ConcreteCategory.congr_hom (graded22_homologyπ C D L hL) z
  change (gradedPositiveHomologyMap C D 2 L hL 1).hom ((C.homologyπ 4).hom z) =
    (D.homologyπ 2).hom ((graded22CyclesMap C D L hL).hom z) at h
  rw [hz] at h
  exact h

/-- Specialized actual cap readback, with the actual relative support
quotients and the original SC20/PD01/PD02 operations. -/
theorem smallHomologyCap22_readback (Y : TopCat.{0}) (A B : Set Y)
    (τ : ((TopPair.toSSetPair.obj (PD03Reentry1024.subsetPair Y A)).chainComplex coeff).X 2 ⟶ coeff)
    (hτ : ((TopPair.toSSetPair.obj (PD03Reentry1024.subsetPair Y A)).chainComplex coeff).d 3 2 ≫ τ = 0)
    (z : ((PD03Reentry1024.unionSmallPair Y A B).chainComplex coeff).cycles 4) :
    (smallHomologyCap Y A B SC20.actual PD01Data.actual PD02Data.actual 2 τ hτ 2).hom
      ((((PD03Reentry1024.unionSmallPair Y A B).chainComplex coeff).homologyπ 4).hom z) =
    (((TopPair.toSSetPair.obj (PD03Reentry1024.subsetPair Y B)).chainComplex coeff).homologyπ 2).hom
      (((TopPair.toSSetPair.obj (PD03Reentry1024.subsetPair Y B)).chainComplex coeff).moduleCatCyclesMk
        ((unionCap Y A B SC20.actual PD01Data.actual PD02Data.actual 2 2 τ).hom
          ((((PD03Reentry1024.unionSmallPair Y A B).chainComplex coeff).iCycles 4).hom z))
        1 (by simp)
        (graded22_output_closed
          ((PD03Reentry1024.unionSmallPair Y A B).chainComplex coeff)
          ((TopPair.toSSetPair.obj (PD03Reentry1024.subsetPair Y B)).chainComplex coeff)
          (fun q => unionCap Y A B SC20.actual PD01Data.actual PD02Data.actual 2 q τ)
          (fun q => unionCap_boundary Y A B SC20.actual PD01Data.actual PD02Data.actual 2 q τ hτ) z)) :=
  graded22_homologyMap_readback _ _ _ _ z

#print axioms graded22_homologyMap_readback
#print axioms smallHomologyCap22_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040SigmaModel
