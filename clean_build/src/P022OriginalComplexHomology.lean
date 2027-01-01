import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.AD06

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 500000

open CategoryTheory CategoryTheory.Limits

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P022OriginalComplex
open SC20Actual P022Homological
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

/-- Apply the original additive rational-to-physical-complex functor to an
already constructed chain homotopy equivalence, then use the original target
isomorphisms. This construction assumes no new quasi-isomorphism. -/
def transportedEquivalence {C D : ChainComplex (ModuleCat ℚ) ℕ}
    (e : HomotopyEquiv C D) {C' D' : ChainComplex (ModuleCat ℂ) ℕ}
    (i : CurrentCoefficients.complexifyChain.obj C ≅ C')
    (j : CurrentCoefficients.complexifyChain.obj D ≅ D') : HomotopyEquiv C' D' :=
  (HomotopyEquiv.ofIso i.symm).trans
    ((CurrentCoefficients.complexify.mapHomotopyEquiv e).trans (HomotopyEquiv.ofIso j))

/-- Retarget only the forward map along the original scalar naturality square. -/
def originalEquivalence {C D : ChainComplex (ModuleCat ℚ) ℕ}
    (e : HomotopyEquiv C D) {C' D' : ChainComplex (ModuleCat ℂ) ℕ}
    (i : CurrentCoefficients.complexifyChain.obj C ≅ C')
    (j : CurrentCoefficients.complexifyChain.obj D ≅ D') (g : C' ⟶ D')
    (square : CurrentCoefficients.complexifyChain.map e.hom ≫ j.hom = i.hom ≫ g) :
    HomotopyEquiv C' D' :=
  (transportedEquivalence e i j).copy (Homotopy.ofEq (by
    change i.inv ≫ (CurrentCoefficients.complexifyChain.map e.hom ≫ j.hom) = g
    rw [square, ←Category.assoc, Iso.inv_hom_id, Category.id_comp]))

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)

abbrev absoluteAdmissible :=
  (filledSmoothBoundaryPair x d n hn).right.chainComplex CurrentCoefficients.ccCoeff
abbrev absoluteOrdinary :=
  (TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)).right.chainComplex CurrentCoefficients.ccCoeff
abbrev relativeAdmissible :=
  (filledSmoothBoundaryPair x d n hn).chainComplex CurrentCoefficients.ccCoeff
abbrev relativeOrdinary :=
  (TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)).chainComplex CurrentCoefficients.ccCoeff
abbrev boundaryAdmissible :=
  (filledSmoothBoundaryPair x d n hn).left.chainComplex CurrentCoefficients.ccCoeff
abbrev boundaryOrdinary :=
  (TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)).left.chainComplex CurrentCoefficients.ccCoeff

abbrev absoluteMap : absoluteAdmissible x d n hn ⟶ absoluteOrdinary x d n hn :=
  SSet.chainComplexMap (filledSmoothBoundaryInclusion x d n hn).right CurrentCoefficients.ccCoeff
abbrev relativeMap : relativeAdmissible x d n hn ⟶ relativeOrdinary x d n hn :=
  SSetPair.chainComplexMap (filledSmoothBoundaryInclusion x d n hn) CurrentCoefficients.ccCoeff
abbrev boundaryMap : boundaryAdmissible x d n hn ⟶ boundaryOrdinary x d n hn :=
  SSet.chainComplexMap (filledSmoothBoundaryInclusion x d n hn).left CurrentCoefficients.ccCoeff

def smoothAbsoluteComplexIso :
    CurrentCoefficients.complexifyChain.obj (AD06.absoluteAdmissible x d n hn) ≅
      absoluteAdmissible x d n hn :=
  CurrentCoefficients.tensorSSetActualNat.app (filledSmoothBoundaryPair x d n hn).right

def ordinaryAbsoluteComplexIso :
    CurrentCoefficients.complexifyChain.obj (AD06.absoluteOrdinary x d n hn) ≅
      absoluteOrdinary x d n hn :=
  (SC20.actual.carrier x d n hn).ordinaryComplex

theorem absolute_scalar_square :
    CurrentCoefficients.complexifyChain.map (AD06.absoluteMap x d n hn) ≫
      (ordinaryAbsoluteComplexIso x d n hn).hom =
    (smoothAbsoluteComplexIso x d n hn).hom ≫ absoluteMap x d n hn :=
  CurrentCoefficients.tensorSSetActualNat.hom.naturality (filledSmoothBoundaryInclusion x d n hn).right

theorem relative_scalar_square :
    CurrentCoefficients.complexifyChain.map (AD06.relativeMap x d n hn) ≫
      (SC20.actual.carrier x d n hn).relativeComplex.hom =
    (SC20.actual.carrier x d n hn).smoothRelativeComplex.hom ≫ relativeMap x d n hn :=
  SC20.actual.complexNatural x d n hn

/-- The whole absolute physical-complex comparison, transported from the
same Raw-dependent global rational chain equivalence. -/
def absoluteChainEquivalence : HomotopyEquiv (absoluteAdmissible x d n hn) (absoluteOrdinary x d n hn) :=
  originalEquivalence (AD06.absoluteChainEquivalence x d n hn raw)
    (smoothAbsoluteComplexIso x d n hn) (ordinaryAbsoluteComplexIso x d n hn)
    (absoluteMap x d n hn) (absolute_scalar_square x d n hn)

/-- The original relative SC20 complexification isomorphisms transport the
same actual relative equivalence to the literal ccCoeff pair-chain map. -/
def relativeChainEquivalence : HomotopyEquiv (relativeAdmissible x d n hn) (relativeOrdinary x d n hn) :=
  originalEquivalence (AD06.relativeChainEquivalence x d n hn raw)
    (SC20.actual.carrier x d n hn).smoothRelativeComplex
    (SC20.actual.carrier x d n hn).relativeComplex
    (relativeMap x d n hn) (relative_scalar_square x d n hn)

def boundaryRationalEquivalence : HomotopyEquiv
    ((filledSmoothBoundaryPair x d n hn).left.chainComplex rationalCoeff)
    ((TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)).left.chainComplex rationalCoeff) :=
  letI := AD06.boundary_quasiIso x d n hn raw
  equivalenceFromSplitCone (AD06.boundaryMap x d n hn)

/-- The same original boundary simplices with the original physical complex coefficient. -/
def boundaryChainEquivalence : HomotopyEquiv (boundaryAdmissible x d n hn) (boundaryOrdinary x d n hn) :=
  originalEquivalence (boundaryRationalEquivalence x d n hn raw)
    (CurrentCoefficients.tensorSSetActualNat.app (filledSmoothBoundaryPair x d n hn).left)
    (CurrentCoefficients.tensorSSetActualNat.app
      (TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)).left)
    (boundaryMap x d n hn)
    (CurrentCoefficients.tensorSSetActualNat.hom.naturality (filledSmoothBoundaryInclusion x d n hn).left)

@[simp] theorem absoluteChainEquivalence_original :
    (absoluteChainEquivalence x d n hn raw).hom = absoluteMap x d n hn := rfl

@[simp] theorem relativeChainEquivalence_original :
    (relativeChainEquivalence x d n hn raw).hom = relativeMap x d n hn := rfl

@[simp] theorem boundaryChainEquivalence_original :
    (boundaryChainEquivalence x d n hn raw).hom = boundaryMap x d n hn := rfl

include raw in
theorem absolute_quasiIso : QuasiIso (absoluteMap x d n hn) :=
  (absoluteChainEquivalence x d n hn raw).quasiIso_hom

include raw in
theorem relative_quasiIso : QuasiIso (relativeMap x d n hn) :=
  (relativeChainEquivalence x d n hn raw).quasiIso_hom

include raw in
theorem boundary_quasiIso : QuasiIso (boundaryMap x d n hn) :=
  (boundaryChainEquivalence x d n hn raw).quasiIso_hom

def absoluteHomologyIso (q : ℕ) :
    (absoluteAdmissible x d n hn).homology q ≅ (absoluteOrdinary x d n hn).homology q :=
  (absoluteChainEquivalence x d n hn raw).toHomologyIso q

def relativeHomologyIso (q : ℕ) :
    (relativeAdmissible x d n hn).homology q ≅ (relativeOrdinary x d n hn).homology q :=
  (relativeChainEquivalence x d n hn raw).toHomologyIso q

def boundaryHomologyIso (q : ℕ) :
    (boundaryAdmissible x d n hn).homology q ≅ (boundaryOrdinary x d n hn).homology q :=
  (boundaryChainEquivalence x d n hn raw).toHomologyIso q

@[simp] theorem absoluteHomologyIso_original (q : ℕ) :
    (absoluteHomologyIso x d n hn raw q).hom =
      HomologicalComplex.homologyMap
        (SSet.chainComplexMap (filledSmoothBoundaryInclusion x d n hn).right CurrentCoefficients.ccCoeff) q := rfl

@[simp] theorem relativeHomologyIso_original (q : ℕ) :
    (relativeHomologyIso x d n hn raw q).hom =
      HomologicalComplex.homologyMap
        (SSetPair.chainComplexMap (filledSmoothBoundaryInclusion x d n hn) CurrentCoefficients.ccCoeff) q := rfl

@[simp] theorem boundaryHomologyIso_original (q : ℕ) :
    (boundaryHomologyIso x d n hn raw q).hom =
      HomologicalComplex.homologyMap
        (SSet.chainComplexMap (filledSmoothBoundaryInclusion x d n hn).left CurrentCoefficients.ccCoeff) q := rfl

/-- The original quotient square also remains literal after scalar extension. -/
theorem original_quotient :
    absoluteMap x d n hn ≫
      (TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)).chainComplexπ CurrentCoefficients.ccCoeff =
    (filledSmoothBoundaryPair x d n hn).chainComplexπ CurrentCoefficients.ccCoeff ≫ relativeMap x d n hn :=
  SSetPair.chainComplexπ_naturality CurrentCoefficients.ccCoeff (filledSmoothBoundaryInclusion x d n hn)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P022OriginalComplex
