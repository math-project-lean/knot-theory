import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06RationalizedCycleMaps
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open DG01.RationalCap
variable {C : ChainComplex (ModuleCat ℤ) ℕ} {Q : ChainComplex (ModuleCat ℚ) ℕ}
variable (f : C ⟶ asIntegerComplex.obj Q) (k : ℕ) (v : C.cycles k)
def rationalCycleFromIntegral : Q.cycles k :=
  ((Q.sc k).mapCyclesIso asIntegerModule).hom.hom ((HomologicalComplex.cyclesMap f k).hom v)
theorem rationalCycleFromIntegral_i :
    (Q.iCycles k).hom (rationalCycleFromIntegral f k v) = (f.f k).hom ((C.iCycles k).hom v) := by
  have h := ConcreteCategory.congr_hom (rationalCycleImage_i (Q.sc k)) ((HomologicalComplex.cyclesMap f k).hom v)
  exact h.trans (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i f k) v)
theorem rationalCycleFromIntegral_π :
    (Q.homologyπ k).hom (rationalCycleFromIntegral f k v) =
      (((asIntegerHomologyNat k).app Q).hom.hom ((HomologicalComplex.homologyMap f k).hom ((C.homologyπ k).hom v))) := by
  have h := ConcreteCategory.congr_hom (rationalCycleImage_π (Q.sc k)) ((HomologicalComplex.cyclesMap f k).hom v)
  have h' := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality f k) v
  exact h.trans (congrArg (((asIntegerHomologyNat k).app Q).hom.hom) h'.symm)
#print axioms rationalCycleFromIntegral_i
#print axioms rationalCycleFromIntegral_π
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
