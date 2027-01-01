import P040ReuseCoefficient730Homology
noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Gauss730Coefficient
set_option maxHeartbeats 100000
set_option maxRecDepth 1024
theorem rationalCycleImage_i (S : ShortComplex (ModuleCat ℚ)) :
    (S.mapCyclesIso rationalRestriction).hom ≫ rationalRestriction.map S.iCycles = (S.map rationalRestriction).iCycles :=
  S.mapCyclesIso_hom_iCycles _
theorem rationalCycleImage_π (S : ShortComplex (ModuleCat ℚ)) :
    (S.mapCyclesIso rationalRestriction).hom ≫ rationalRestriction.map S.homologyπ =
      (S.map rationalRestriction).homologyπ ≫ (S.mapHomologyIso rationalRestriction).hom := by
  let F := rationalRestriction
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

open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass KnotHolonomy.Geometry.SurfaceHomology

theorem integerRationalHomologyMap_cycle (X : SSet) (n : ℕ)
    (a : integerCoefficient ⟶ (X.chainComplex integerCoefficient).cycles n)
    (b : rationalCoefficient ⟶ (X.chainComplex rationalCoefficient).cycles n)
    (h : a ≫ (X.chainComplex integerCoefficient).iCycles n ≫ (integerRationalChainMap X).f n =
      coefficientInclusion ≫ rationalRestriction.map (b ≫ (X.chainComplex rationalCoefficient).iCycles n)) :
    a ≫ (X.chainComplex integerCoefficient).homologyπ n ≫ integerRationalHomologyMap X n =
      coefficientInclusion ≫ rationalRestriction.map (b ≫ (X.chainComplex rationalCoefficient).homologyπ n) := by
  let S := (X.chainComplex rationalCoefficient).sc n
  have hc : a ≫ HomologicalComplex.cyclesMap (integerRationalChainMap X) n ≫
      (S.mapCyclesIso rationalRestriction).hom = coefficientInclusion ≫ rationalRestriction.map b := by
    apply (cancel_mono (rationalRestriction.map S.iCycles)).mp
    erw [Category.assoc,Category.assoc,rationalCycleImage_i,HomologicalComplex.cyclesMap_i]
    erw [Category.assoc,←Functor.map_comp]
    change a ≫ (X.chainComplex integerCoefficient).iCycles n ≫ (integerRationalChainMap X).f n =
      coefficientInclusion ≫ rationalRestriction.map (b ≫ (X.chainComplex rationalCoefficient).iCycles n)
    exact h
  unfold integerRationalHomologyMap
  erw [←Category.assoc ((X.chainComplex integerCoefficient).homologyπ n),
    HomologicalComplex.homologyπ_naturality,Category.assoc,←rationalCycleImage_π]
  erw [←Category.assoc,←Category.assoc,hc,Category.assoc,←Functor.map_comp]

#print axioms integerRationalHomologyMap_cycle
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Gauss730Coefficient
