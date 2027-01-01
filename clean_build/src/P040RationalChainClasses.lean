import P040IntegralRationalEvaluation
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

def rationalChainRepresentative (v : ((intChains Y).sc k).g.hom.ker) :
    ((awQChains Y).sc k).g.hom.ker :=
  ((awQChains Y).sc k).moduleCatCyclesIso.hom.hom
    (PD06.rationalCycleFromIntegral (basisCoefficientChain Y) k
      (((intChains Y).sc k).moduleCatCyclesIso.inv.hom v))

lemma rationalChainRepresentative_val (v : ((intChains Y).sc k).g.hom.ker) :
    (rationalChainRepresentative Y k v).val = fromIntegerBasis k v.val := by
  have h := ConcreteCategory.congr_hom ((awQChains Y).sc k).moduleCatCyclesIso_hom_i
    (PD06.rationalCycleFromIntegral (basisCoefficientChain Y) k
      (((intChains Y).sc k).moduleCatCyclesIso.inv.hom v))
  change (rationalChainRepresentative Y k v).val = _ at h
  exact h.trans ((PD06.rationalCycleFromIntegral_i (basisCoefficientChain Y) k
    (((intChains Y).sc k).moduleCatCyclesIso.inv.hom v)).trans
      (congrArg (fromIntegerBasis k)
        (ConcreteCategory.congr_hom ((intChains Y).sc k).moduleCatCyclesIso_inv_iCycles v)))

lemma homologyCoefficientMap_moduleClass (v : ((intChains Y).sc k).g.hom.ker) :
    (homologyCoefficientMap Y k).hom (moduleHomologyClass ((intChains Y).sc k) v) =
      moduleHomologyClass ((awQChains Y).sc k) (rationalChainRepresentative Y k v) := by
  change (homologyCoefficientMap Y k).hom
    (((intChains Y).homologyπ k).hom (((intChains Y).sc k).moduleCatCyclesIso.inv.hom v)) = _
  rw [homologyCoefficientMap_cycle]
  change ((awQChains Y).homologyπ k).hom _ =
    ((awQChains Y).homologyπ k).hom (((awQChains Y).sc k).moduleCatCyclesIso.inv.hom
      (((awQChains Y).sc k).moduleCatCyclesIso.hom.hom _))
  exact congrArg ((awQChains Y).homologyπ k).hom
    (ConcreteCategory.congr_hom ((awQChains Y).sc k).moduleCatCyclesIso.hom_inv_id _).symm

#print axioms rationalChainRepresentative_val
#print axioms homologyCoefficientMap_moduleClass
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalX
