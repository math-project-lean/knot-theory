import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01IntegralRationalPairNaturality

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory DifferentialGeometry.Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open DG01.RationalCap

/-- Forgetting the rational scalar action preserves the literal closed-chain
class through the fixed canonical homology comparison. -/
theorem originalIntegerForget_class (S : ShortComplex (ModuleCat.{0} ℚ))
    (a : S.g.hom.ker) (b : (S.map asIntegerModule).g.hom.ker)
    (hab : b.val = a.val) :
    (S.mapHomologyIso asIntegerModule).hom
      (moduleHomologyClass (S.map asIntegerModule) b) = moduleHomologyClass S a := by
  let F := asIntegerModule
  let T := S.map F
  let H := S.moduleCatLeftHomologyData
  let G := H.map F
  let z := T.moduleCatCyclesIso.inv b
  have he : G.cyclesIso.hom z = a := by
    apply (ModuleCat.mono_iff_injective G.i).mp inferInstance
    have h := ConcreteCategory.congr_hom G.cyclesIso_hom_comp_i z
    have k := ConcreteCategory.congr_hom T.moduleCatCyclesIso_inv_iCycles b
    change G.i (G.cyclesIso.hom z) = a.val
    exact h.trans (k.trans hab)
  have hp : G.homologyIso.hom (moduleHomologyClass T b) = G.π a := by
    have h := ConcreteCategory.congr_hom G.homologyπ_comp_homologyIso_hom z
    change G.homologyIso.hom (moduleHomologyClass T b) = G.π (G.cyclesIso.hom z) at h
    exact h.trans (congrArg G.π he)
  rw [H.mapHomologyIso_eq F]
  change (F.map H.homologyIso.inv) (G.homologyIso.hom (moduleHomologyClass T b)) = _
  rw [hp]
  change H.homologyIso.inv (H.π a) = moduleHomologyClass S a
  exact ConcreteCategory.congr_hom H.π_comp_homologyIso_inv a

#print axioms originalIntegerForget_class
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
