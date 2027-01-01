import P040DG11ModelSquareCycle
import P040DG11RelativeNaturality

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open Set CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040ProductSquare
open DG01 DG01.RationalCap PD04 P040DG05 P040SigmaModel P040DG11 PD03Reentry1024

abbrev modelShuffleToPuncture4 := modelComparisonChain ≫ modelFullToPuncture4

theorem modelShuffleToPuncture4_π :
    modelSmallPair.chainComplexπ coeff ≫ modelShuffleToPuncture4 =
      qSubsetπ ({(0:V 4)}ᶜ : Set (V 4)) := by
  unfold modelShuffleToPuncture4
  rw [←Category.assoc,publicUnionComparison_π,modelFullToPuncture4_π]

theorem joinedShuffleCube22_puncture_closed :
    ((punctureQ 4).d 4 3).hom
      (((qSubsetπ ({(0:V 4)}ᶜ : Set (V 4))).f 4).hom joinedShuffleCube22) = 0 := by
  have hp := ConcreteCategory.congr_hom
    (congrArg (fun f => f.f 4) modelShuffleToPuncture4_π) joinedShuffleCube22
  change (modelShuffleToPuncture4.f 4).hom
    (((modelSmallPair.chainComplexπ coeff).f 4).hom joinedShuffleCube22) = _ at hp
  have h := ConcreteCategory.congr_hom (modelShuffleToPuncture4.comm 4 3)
    (((modelSmallPair.chainComplexπ coeff).f 4).hom joinedShuffleCube22)
  change ((punctureQ 4).d 4 3).hom ((modelShuffleToPuncture4.f 4).hom _) =
    (modelShuffleToPuncture4.f 3).hom ((modelSmallChain.d 4 3).hom _) at h
  have hz := h.trans ((congrArg (modelShuffleToPuncture4.f 3).hom
    joinedShuffleCube22_closed).trans (map_zero _))
  exact (congrArg ((punctureQ 4).d 4 3).hom hp.symm).trans hz

/-- Actual full puncture representative of the calibrated shuffle class. -/
theorem joinedShuffleCube22_quotient_class :
    quotientCycleClass (TopCat.of (V 4)) ({(0:V 4)}ᶜ) 3 joinedShuffleCube22
      joinedShuffleCube22_puncture_closed = P040ProductCube.rationalLiteralFourClass := by
  have he : (HomologicalComplex.homologyMap modelShuffleToPuncture4 4).hom
      ((modelSmallChain.homologyπ 4).hom joinedShuffleCube22Cycle) =
      quotientCycleClass (TopCat.of (V 4)) ({(0:V 4)}ᶜ) 3 joinedShuffleCube22
        joinedShuffleCube22_puncture_closed := by
    unfold joinedShuffleCube22Cycle quotientCycleClass
    erw [HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk]
    apply congrArg ((punctureQ 4).homologyπ 4).hom
    apply (punctureQ 4).moduleCat_iCycles_injective 4
    rw [HomologicalComplex.iCycles_moduleCatCyclesMk,HomologicalComplex.iCycles_moduleCatCyclesMk]
    exact ConcreteCategory.congr_hom (congrArg (fun f => f.f 4) modelShuffleToPuncture4_π) _
  rw [←he]
  simpa only [modelShuffleToPuncture4,HomologicalComplex.homologyMap_comp,
    ModuleCat.hom_comp,LinearMap.comp_apply] using joinedShuffleCube22_class

#print axioms joinedShuffleCube22_quotient_class
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040ProductSquare
