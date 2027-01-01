import P040IntegralRationalEvaluation

/-! The cohomology coefficient map has exactly the literal cochain
extension as representative, independently of representative choices. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 4000
open CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalX
open DG01 DG01.RationalCap

variable (Y : TopCat.{0}) (k : ℕ)

def rationalCochainCycle (v : (intDual Y).cycles k) : (qDual Y).cycles k :=
  (((qDual Y).sc k).mapCyclesIso asIntegerModule).hom.hom
    ((HomologicalComplex.cyclesMap (cochainCoefficientMap Y) k).hom v)

lemma rationalCochainCycle_i (v : (intDual Y).cycles k) :
    ((qDual Y).iCycles k).hom (rationalCochainCycle Y k v) =
      rationalizeCochain Y k (((intDual Y).iCycles k).hom v) := by
  have h := ConcreteCategory.congr_hom (PD06.rationalCycleImage_i ((qDual Y).sc k))
    ((HomologicalComplex.cyclesMap (cochainCoefficientMap Y) k).hom v)
  exact h.trans (ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (cochainCoefficientMap Y) k) v)

lemma cohomologyCoefficientMap_cycle (v : (intDual Y).cycles k) :
    (cohomologyCoefficientMap Y k).hom (((intDual Y).homologyπ k).hom v) =
      ((qDual Y).homologyπ k).hom (rationalCochainCycle Y k v) := by
  have h := ConcreteCategory.congr_hom (PD06.rationalCycleImage_π ((qDual Y).sc k))
    ((HomologicalComplex.cyclesMap (cochainCoefficientMap Y) k).hom v)
  have h' := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (cochainCoefficientMap Y) k) v
  exact (h.trans (congrArg (((asIntegerCohomologyNat k).app (qDual Y)).hom.hom) h'.symm)).symm

def rationalCochainRepresentative (v : ((intDual Y).sc k).g.hom.ker) : ((qDual Y).sc k).g.hom.ker :=
  ((qDual Y).sc k).moduleCatCyclesIso.hom.hom
    (rationalCochainCycle Y k (((intDual Y).sc k).moduleCatCyclesIso.inv.hom v))

lemma rationalCochainRepresentative_val (v : ((intDual Y).sc k).g.hom.ker) :
    (rationalCochainRepresentative Y k v).val = rationalizeCochain Y k v.val := by
  have h := ConcreteCategory.congr_hom ((qDual Y).sc k).moduleCatCyclesIso_hom_i
    (rationalCochainCycle Y k (((intDual Y).sc k).moduleCatCyclesIso.inv.hom v))
  change (rationalCochainRepresentative Y k v).val = _ at h
  exact h.trans ((rationalCochainCycle_i Y k
    (((intDual Y).sc k).moduleCatCyclesIso.inv.hom v)).trans
      (congrArg (rationalizeCochain Y k)
        (ConcreteCategory.congr_hom ((intDual Y).sc k).moduleCatCyclesIso_inv_iCycles v)))

lemma cohomologyCoefficientMap_moduleClass (v : ((intDual Y).sc k).g.hom.ker) :
    (cohomologyCoefficientMap Y k).hom (moduleHomologyClass ((intDual Y).sc k) v) =
      moduleHomologyClass ((qDual Y).sc k) (rationalCochainRepresentative Y k v) := by
  change (cohomologyCoefficientMap Y k).hom
    (((intDual Y).homologyπ k).hom (((intDual Y).sc k).moduleCatCyclesIso.inv.hom v)) = _
  rw [cohomologyCoefficientMap_cycle]
  change ((qDual Y).homologyπ k).hom _ =
    ((qDual Y).homologyπ k).hom (((qDual Y).sc k).moduleCatCyclesIso.inv.hom
      (((qDual Y).sc k).moduleCatCyclesIso.hom.hom _))
  exact congrArg ((qDual Y).homologyπ k).hom
    (ConcreteCategory.congr_hom ((qDual Y).sc k).moduleCatCyclesIso.hom_inv_id _).symm

#print axioms rationalCochainRepresentative_val
#print axioms cohomologyCoefficientMap_moduleClass
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalX
