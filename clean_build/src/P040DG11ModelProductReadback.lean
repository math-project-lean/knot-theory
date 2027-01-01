import P040DG11ModelProductCycle
import P040DG11RelativeNaturality

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open Set CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040ProductCube
open DG01 DG01.RationalCap PD04 P040DG05 P040DG06 P040DG11 PD03Reentry1024

abbrev modelShuffleToPuncture8 := modelComparisonChain ≫ modelFullToPuncture8

theorem modelShuffleToPuncture8_π :
    modelSmallPair.chainComplexπ coeff ≫ modelShuffleToPuncture8 =
      qSubsetπ ({(0:V 8)}ᶜ : Set (V 8)) := by
  unfold modelShuffleToPuncture8
  rw [←Category.assoc,publicUnionComparison_π,modelFullToPuncture8_π]

theorem joinedShuffleCube44_puncture_closed :
    ((punctureQ 8).d 8 7).hom
      (((qSubsetπ ({(0:V 8)}ᶜ : Set (V 8))).f 8).hom joinedShuffleCube44) = 0 := by
  have hp := ConcreteCategory.congr_hom
    (congrArg (fun f => f.f 8) modelShuffleToPuncture8_π) joinedShuffleCube44
  change (modelShuffleToPuncture8.f 8).hom
    (((modelSmallPair.chainComplexπ coeff).f 8).hom joinedShuffleCube44) = _ at hp
  have h := ConcreteCategory.congr_hom (modelShuffleToPuncture8.comm 8 7)
    (((modelSmallPair.chainComplexπ coeff).f 8).hom joinedShuffleCube44)
  change ((punctureQ 8).d 8 7).hom ((modelShuffleToPuncture8.f 8).hom _) =
    (modelShuffleToPuncture8.f 7).hom ((modelSmallChain.d 8 7).hom _) at h
  have hz := h.trans ((congrArg (modelShuffleToPuncture8.f 7).hom
    joinedShuffleCube44_closed).trans (map_zero _))
  exact (congrArg ((punctureQ 8).d 8 7).hom hp.symm).trans hz

/-- Actual full puncture representative of the calibrated shuffle class. -/
theorem joinedShuffleCube44_quotient_class :
    quotientCycleClass (TopCat.of (V 8)) ({(0:V 8)}ᶜ) 7 joinedShuffleCube44
      joinedShuffleCube44_puncture_closed = rationalLiteralEightClass := by
  have he : (HomologicalComplex.homologyMap modelShuffleToPuncture8 8).hom
      ((modelSmallChain.homologyπ 8).hom joinedShuffleCube44Cycle) =
      quotientCycleClass (TopCat.of (V 8)) ({(0:V 8)}ᶜ) 7 joinedShuffleCube44
        joinedShuffleCube44_puncture_closed := by
    unfold joinedShuffleCube44Cycle quotientCycleClass
    erw [HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk]
    apply congrArg ((punctureQ 8).homologyπ 8).hom
    apply (punctureQ 8).moduleCat_iCycles_injective 8
    rw [HomologicalComplex.iCycles_moduleCatCyclesMk,HomologicalComplex.iCycles_moduleCatCyclesMk]
    exact ConcreteCategory.congr_hom (congrArg (fun f => f.f 8) modelShuffleToPuncture8_π) _
  rw [←he]
  simpa only [modelShuffleToPuncture8,HomologicalComplex.homologyMap_comp,
    ModuleCat.hom_comp,LinearMap.comp_apply] using joinedShuffleCube44_class

#print axioms joinedShuffleCube44_quotient_class
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040ProductCube
