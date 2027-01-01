import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06RationalizeLiteralCutLifts
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open DG01.RationalCap
theorem rationalCycleImage_i (S : ShortComplex (ModuleCat ℚ)) :
    (S.mapCyclesIso asIntegerModule).hom ≫ asIntegerModule.map S.iCycles = (S.map asIntegerModule).iCycles :=
  S.mapCyclesIso_hom_iCycles _
theorem rationalCycleImage_π (S : ShortComplex (ModuleCat ℚ)) :
    (S.mapCyclesIso asIntegerModule).hom ≫ asIntegerModule.map S.homologyπ =
      (S.map asIntegerModule).homologyπ ≫ (S.mapHomologyIso asIntegerModule).hom := by
  let F := asIntegerModule
  let L := S.leftHomologyData
  change (L.map F).cyclesIso.hom ≫ F.map S.homologyπ = (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom
  rw [L.mapHomologyIso_eq F,Iso.trans_hom,←Category.assoc,ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom,Category.assoc]
  apply congrArg (fun f => (L.map F).cyclesIso.hom ≫ f)
  change F.map S.homologyπ = F.map L.π ≫ F.map L.homologyIso.inv
  rw [←Functor.map_comp]
  apply congrArg F.map
  apply (cancel_mono L.homologyIso.hom).mp
  rw [Category.assoc,Iso.inv_hom_id,Category.comp_id,ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom]
  have idc : L.cyclesIso.hom = 𝟙 S.cycles := by
    apply (cancel_mono S.iCycles).mp
    rw [Category.id_comp]
    exact L.cyclesIso_hom_comp_i
  rw [idc,Category.id_comp]
#print axioms rationalCycleImage_π
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
