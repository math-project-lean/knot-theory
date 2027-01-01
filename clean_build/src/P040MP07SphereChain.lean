import P040DG11AbsoluteProductCharts

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040MP07
open DG01 DG01.RationalCap DG08 DG08.CurrentSphereGeometry P040DG11

/-- The actual retained positive north-minus-south sphere cycle, with no
replacement fundamental-class choice. -/
def originalSphereChain : (awQChains (TopCat.of Sphere2)).X 2 :=
  ((awQChains (TopCat.of Sphere2)).iCycles 2).hom DG08.positiveRationalSphereCycle

theorem originalSphereChain_closed :
    ((awQChains (TopCat.of Sphere2)).d 2 1).hom originalSphereChain = 0 :=
  ConcreteCategory.congr_hom ((awQChains (TopCat.of Sphere2)).iCycles_d 2 1)
    DG08.positiveRationalSphereCycle

theorem originalSphereChain_class :
    absoluteCycleClass (TopCat.of Sphere2) 1 originalSphereChain originalSphereChain_closed =
      DG08.currentPositiveSphereGenerator := by
  have hcycle : (awQChains (TopCat.of Sphere2)).moduleCatCyclesMk
      originalSphereChain 1 (by simp) originalSphereChain_closed = DG08.positiveRationalSphereCycle := by
    apply (awQChains (TopCat.of Sphere2)).moduleCat_iCycles_injective 2
    simp only [HomologicalComplex.iCycles_moduleCatCyclesMk]
    rfl
  unfold absoluteCycleClass
  rw [hcycle]
  exact DG08.positiveRationalSphereCycle_class

#print axioms originalSphereChain_class
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040MP07
