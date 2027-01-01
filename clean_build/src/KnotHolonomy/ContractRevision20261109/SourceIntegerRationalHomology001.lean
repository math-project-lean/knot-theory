import KnotHolonomy.ContractRevision20261109.SourceRationalRestrictionHomology001

/-! The actual integer-to-rational singular homology map, natural in the
space and evaluated on literal cycles. Its loop value is the original
rational loop class with coefficient +1, proved from the same singular edge. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261109.SourceIntegerRationalHomology001
open SourceIntegerRationalChain001 SourceRationalRestrictionHomology001
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
universe u

def integerRationalHomologyMap (X : SSet.{u}) (n : ℕ) :
    X.homology integerCoefficient.{u} n ⟶ rationalRestriction.obj (X.homology rationalCoefficient.{u} n) :=
  HomologicalComplex.homologyMap (integerRationalChainMap X) n ≫
    (restrictionHomologyIso (X.chainComplex rationalCoefficient) n).hom

@[reassoc] theorem integerRationalHomologyMap_naturality {X Y : SSet.{u}} (f : X ⟶ Y) (n : ℕ) :
    SSet.homologyMap f integerCoefficient n ≫ integerRationalHomologyMap Y n=
      integerRationalHomologyMap X n ≫ rationalRestriction.map (SSet.homologyMap f rationalCoefficient n) := by
  have h:=congrArg (fun g=>HomologicalComplex.homologyMap g n) (integerRationalChainMap_naturality f)
  simp only [HomologicalComplex.homologyMap_comp] at h
  unfold integerRationalHomologyMap
  rw [←Category.assoc,h,Category.assoc,restrictionHomologyIso_naturality,Category.assoc]

variable (X : SSet.{u}) (n : ℕ)
variable (cZ : integerCoefficient.{u} ⟶ (X.chainComplex integerCoefficient.{u}).cycles n)
variable (cQ : rationalCoefficient.{u} ⟶ (X.chainComplex rationalCoefficient.{u}).cycles n)
variable (hc : cZ ≫ (X.chainComplex integerCoefficient).iCycles n ≫
    (integerRationalChainMap X).f n=
  coefficientInclusion ≫ rationalRestriction.map cQ ≫
    rationalRestriction.map ((X.chainComplex rationalCoefficient).iCycles n))

include hc in
theorem integerRationalCycles_compatibility :
    cZ ≫ HomologicalComplex.cyclesMap (integerRationalChainMap X) n=
      coefficientInclusion ≫ rationalRestriction.map cQ ≫
        (restrictionComplexCyclesIso (X.chainComplex rationalCoefficient) n).hom := by
  apply (cancel_mono ((restrictedRationalChain X).iCycles n)).1
  rw [Category.assoc,HomologicalComplex.cyclesMap_i]
  rw [Category.assoc,Category.assoc,restrictionComplexCycles_i]
  exact hc

include hc in
theorem integerRationalHomologyMap_cycle :
    cZ ≫ (X.chainComplex integerCoefficient).homologyπ n ≫ integerRationalHomologyMap X n=
      coefficientInclusion ≫ rationalRestriction.map
        (cQ ≫ (X.chainComplex rationalCoefficient).homologyπ n) := by
  unfold integerRationalHomologyMap
  rw [←Category.assoc ((X.chainComplex integerCoefficient).homologyπ n),
    HomologicalComplex.homologyπ_naturality]
  simp only [Category.assoc]
  rw [←Category.assoc cZ (HomologicalComplex.cyclesMap (integerRationalChainMap X) n)
    ((restrictedRationalChain X).homologyπ n ≫
      (restrictionHomologyIso (X.chainComplex rationalCoefficient) n).hom)]
  rw [integerRationalCycles_compatibility X n cZ cQ hc]
  simp only [Category.assoc]
  rw [restrictionComplexCycles_π_hom,rationalRestriction.map_comp]

variable {Y : Type u} [TopologicalSpace Y]

theorem integerRationalHomologyMap_loop {y : Y} (γ : Path y y) :
    loopClassMapZ γ ≫ integerRationalHomologyMap (singularSet Y) 1=
      coefficientInclusion ≫ rationalRestriction.map (loopClassMap γ) := by
  change (loopCycleZ γ ≫ (chainComplexZ Y).homologyπ 1) ≫
      integerRationalHomologyMap (singularSet Y) 1=
    coefficientInclusion ≫ rationalRestriction.map (loopCycle γ ≫ (chainComplexQ Y).homologyπ 1)
  rw [Category.assoc]
  apply integerRationalHomologyMap_cycle
  rw [←Category.assoc,loopCycleZ_iCycles,←rationalRestriction.map_comp,loopCycle_iCycles]
  exact ι_integerRationalDegree (singularSet Y) (pathSimplex γ)

theorem integerRationalHomologyMap_loop_one {y : Y} (γ : Path y y) :
    integerRationalHomologyMap (singularSet Y) 1 (loopClassZ γ)=loopClass γ := by
  have h:=integerRationalHomologyMap_loop γ
  exact congrArg (fun f:integerCoefficient.{u} ⟶ rationalRestriction.obj (H1Object Y)=>
    f (ULift.up (1:ℤ))) h

#print axioms integerRationalHomologyMap_cycle
#print axioms integerRationalHomologyMap_loop_one
end KnotHolonomy.ContractRevision20261109.SourceIntegerRationalHomology001
