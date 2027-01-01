import P040RationalEvaluationClass
import P040DG11NormalizedClass
import P040DG11AbsoluteRestriction

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalX
open DG01 DG01.RationalCap P040DG11

theorem rationalKernelChain_closed (Y : TopCat.{0}) (k : ℕ)
    (c : ((awQChains Y).sc (k+1)).g.hom.ker) :
    ((awQChains Y).d (k+1) k).hom c.val = 0 := by
  have h := c.property
  change ((awQChains Y).d (k+1) ((ComplexShape.down ℕ).next (k+1))).hom c.val = 0 at h
  rw [(ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel (k+1) k from rfl)] at h
  exact h

theorem absoluteCycleClass_kernel (Y : TopCat.{0}) (k : ℕ)
    (c : ((awQChains Y).sc (k+1)).g.hom.ker) :
    absoluteCycleClass Y k c.val (rationalKernelChain_closed Y k c) =
      moduleHomologyClass ((awQChains Y).sc (k+1)) c := by
  change ((awQChains Y).homologyπ (k+1)).hom _ = ((awQChains Y).homologyπ (k+1)).hom _
  apply congrArg ((awQChains Y).homologyπ (k+1)).hom
  apply (ModuleCat.mono_iff_injective ((awQChains Y).iCycles (k+1))).mp inferInstance
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk]
  exact (ConcreteCategory.congr_hom ((awQChains Y).sc (k+1)).moduleCatCyclesIso_inv_iCycles c).symm

theorem normalizedCap_sameClass (Y : TopCat.{0})
    (a : (awQChains Y).X 2 ⟶ coeff) (ha : (awQChains Y).d 3 2 ≫ a = 0)
    (z : (awQChains Y).X 4) (hz : ((awQChains Y).d 4 3).hom z = 0) :
    absoluteCycleClass Y 1 ((rationalAWChains Y 2 2 (normalizedTwo _ a)).hom z)
      (Absolute.cap22_cycle Y _ (normalizedTwo_closed _ a ha) z hz) =
    absoluteCycleClass Y 1 ((rationalAWChains Y 2 2 a).hom z) (Absolute.cap22_cycle Y a ha z hz) := by
  change Absolute.capped Y (normalizedTwo _ a) (normalizedTwo_closed _ a ha) z hz =
    Absolute.capped Y a ha z hz
  rw [←Absolute.capH24_representatives, normalizedTwo_class, Absolute.capH24_representatives]

#print axioms absoluteCycleClass_kernel
#print axioms normalizedCap_sameClass
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalX
