import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.AD04
import P022ActualChainComparison
import P022HomologicalClasses
import P009AD06Receiver

universe uRaw36

/-! The fixed original AD06 augmentation-consumer slice only.

This file computes AD06's original filled-cap comparison using the accepted
AD05 augmentation isomorphisms, including the exact original relative quotient.
It makes no assertion that the whole AD06 species comparison is an isomorphism.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits Manifold
open scoped Simplicial BigOperators Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD06Local
open SC20Actual AD01Reentry1013 AD02Reentry1015 AD03Reentry1023 AD05H1051 AD05T1059
open P009Augmentation P009Applications P009Relative P009AD06Receiver
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledChartedSpace

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  {m : ℕ} (U : Fin m → Set (Filled x d n))

/-- A concrete AD06 call of the new canonical AD05 equivalence on both original species. -/
def actualSmallComparison (q : ℕ) :
    (chains (smallSpecies (filledSmoothSingular x d n hn) U)).homology q ⟶
      (chains (smallSpecies (⊤ : (Singular (Y:=Filled x d n)).Subcomplex) U)).homology q :=
  (AD05.smallHomologyIso (filledSmoothSingular x d n hn) U q).inv ≫
    HomologicalComplex.homologyMap (filledTotalInclusion x d n hn U) q ≫
    (AD05.smallHomologyIso (⊤ : (Singular (Y:=Filled x d n)).Subcomplex) U q).hom

theorem actualSmallComparison_original (q : ℕ) :
    actualSmallComparison x d n hn U q =
      HomologicalComplex.homologyMap (filledSmallInclusion x d n hn U) q :=
  filledSmallComparisonViaAD05_eq x d n hn U q

variable (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ)

/-- AD06 reads the original SC20 relative comparison through the actual new AD05
    isomorphisms, on the very same ordinary and admissible quotients. -/
def actualRelativeComparisonOnCech (q : ℕ) :
    (nativeRelativeTotal (subsetSingularInclusion (filledBoundary x d n hn))
      (filledSmoothSingular x d n hn) U).homology q ⟶
    (nativeRelativeTotal (subsetSingularInclusion (filledBoundary x d n hn))
      (⊤ : (Singular (Y:=Filled x d n)).Subcomplex) U).homology q :=
  (AD05.smoothRelativeHomologyIso x d n hn U hU hcov q).hom ≫
    HomologicalComplex.homologyMap (SC20.actual.carrier x d n hn).relativeComparison q ≫
    (AD05.ordinaryRelativeHomologyIso x d n hn U hU hcov q).inv

/-- Re-reading that concrete AD06 call on the original quotient gives exactly
    its original comparison map, with no new comparison or AD04 assumption. -/
theorem actualRelativeComparison_original (q : ℕ) :
    (AD05.smoothRelativeHomologyIso x d n hn U hU hcov q).inv ≫
      actualRelativeComparisonOnCech x d n hn U hU hcov q ≫
      (AD05.ordinaryRelativeHomologyIso x d n hn U hU hcov q).hom =
      HomologicalComplex.homologyMap (SC20.actual.carrier x d n hn).relativeComparison q := by
  simp [actualRelativeComparisonOnCech]

omit hU hcov in
theorem actualOriginalQuotient_on_total (q : ℕ)
    (z : actualTotal (filledSmoothSingular x d n hn) U q) :
    (((TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)).chainComplexπ rationalCoeff).f q).hom
      (((SSet.chainComplexMap (filledSmoothBoundaryInclusion x d n hn).right rationalCoeff).f q).hom
        (((speciesFullAugmentation (filledSmoothSingular x d n hn) U).f q).hom z)) =
    (((SC20.actual.carrier x d n hn).relativeComparison).f q).hom
      ((((filledSmoothBoundaryPair x d n hn).chainComplexπ rationalCoeff).f q).hom
        (((speciesFullAugmentation (filledSmoothSingular x d n hn) U).f q).hom z)) :=
  filled_original_quotient_on_total x d n hn U q z

/-- The selected AD06 slice explicitly consumes the accepted whole AD05 certificate. -/
theorem actualAcceptedInput : AD05Data := AD05Data.actual

end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD06Local

/-! Whole original P022. The six AD06Local declarations above are retained
verbatim. Every new equivalence below is on the original Filled/B chains and
comes from the same rawSelected ordered cover and the explicit split cone. -/
set_option backward.isDefEq.respectTransparency false
set_option warningAsError false
set_option maxRecDepth 8192

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD06
open SC20Actual P022Homological
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)

abbrev absoluteAdmissible := (filledSmoothBoundaryPair x d n hn).right.chainComplex rationalCoeff
abbrev absoluteOrdinary :=
  (TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)).right.chainComplex rationalCoeff
abbrev relativeAdmissible := filledSmoothRelativeQChains x d n hn
abbrev relativeOrdinary := filledRelativeQChains x d n hn

abbrev absoluteMap : absoluteAdmissible x d n hn ⟶ absoluteOrdinary x d n hn :=
  SSet.chainComplexMap (filledSmoothBoundaryInclusion x d n hn).right rationalCoeff
abbrev relativeMap : relativeAdmissible x d n hn ⟶ relativeOrdinary x d n hn :=
  (SC20.actual.carrier x d n hn).relativeComparison
abbrev boundaryMap := SSet.chainComplexMap (filledSmoothBoundaryInclusion x d n hn).left rationalCoeff

include raw

theorem absolute_quasiIso : QuasiIso (absoluteMap x d n hn) :=
  P022ActualChainComparison.absolute_quasiIso x d n hn raw

theorem relative_quasiIso : QuasiIso (relativeMap x d n hn) :=
  P022ActualChainComparison.relative_quasiIso x d n hn raw

theorem boundary_quasiIso : QuasiIso (boundaryMap x d n hn) :=
  P022ActualChainComparison.boundary_quasiIso x d n hn raw

def absoluteHomologyIso (q : ℕ) :
    (absoluteAdmissible x d n hn).homology q ≅ (absoluteOrdinary x d n hn).homology q :=
  letI := absolute_quasiIso x d n hn raw
  isoOfQuasiIsoAt (absoluteMap x d n hn) q

def relativeHomologyIso (q : ℕ) :
    (relativeAdmissible x d n hn).homology q ≅ (relativeOrdinary x d n hn).homology q :=
  letI := relative_quasiIso x d n hn raw
  isoOfQuasiIsoAt (relativeMap x d n hn) q

def boundaryHomologyIso (q : ℕ) :=
  letI := boundary_quasiIso x d n hn raw
  isoOfQuasiIsoAt (boundaryMap x d n hn) q

@[simp] theorem absoluteHomologyIso_original (q : ℕ) :
    (absoluteHomologyIso x d n hn raw q).hom =
      HomologicalComplex.homologyMap
        (SSet.chainComplexMap (filledSmoothBoundaryInclusion x d n hn).right rationalCoeff) q := rfl

@[simp] theorem relativeHomologyIso_original (q : ℕ) :
    (relativeHomologyIso x d n hn raw q).hom =
      HomologicalComplex.homologyMap (SC20.actual.carrier x d n hn).relativeComparison q := rfl

def absoluteSplitCone : Homotopy (𝟙 (cone (absoluteMap x d n hn))) 0 :=
  letI := absolute_quasiIso x d n hn raw
  splitAcyclicCone (absoluteMap x d n hn)

def relativeSplitCone : Homotopy (𝟙 (cone (relativeMap x d n hn))) 0 :=
  letI := relative_quasiIso x d n hn raw
  splitAcyclicCone (relativeMap x d n hn)

def absoluteChainEquivalence :
    HomotopyEquiv (absoluteAdmissible x d n hn) (absoluteOrdinary x d n hn) :=
  coneHomotopyEquiv (absoluteMap x d n hn) (absoluteSplitCone x d n hn raw)

def relativeChainEquivalence :
    HomotopyEquiv (relativeAdmissible x d n hn) (relativeOrdinary x d n hn) :=
  coneHomotopyEquiv (relativeMap x d n hn) (relativeSplitCone x d n hn raw)

/-- Literal Hom_Q cochains; E is the original rational or complex coefficient. -/
def absoluteCohomologyIso (E : ModuleCat ℚ) (q : ℕ) :
    (dualComplex (absoluteOrdinary x d n hn) E).homology q ≅
      (dualComplex (absoluteAdmissible x d n hn) E).homology q :=
  letI := absolute_quasiIso x d n hn raw
  cohomologyIsoFromSplitCone (absoluteMap x d n hn) E q

def relativeCohomologyIso (E : ModuleCat ℚ) (q : ℕ) :
    (dualComplex (relativeOrdinary x d n hn) E).homology q ≅
      (dualComplex (relativeAdmissible x d n hn) E).homology q :=
  letI := relative_quasiIso x d n hn raw
  cohomologyIsoFromSplitCone (relativeMap x d n hn) E q

abbrev absoluteRationalCohomologyIso (q : ℕ) :=
  absoluteCohomologyIso x d n hn raw rationalCoeff q
abbrev relativeRationalCohomologyIso (q : ℕ) :=
  relativeCohomologyIso x d n hn raw rationalCoeff q

/-- The same Hom_Q carrier, now retaining its original pointwise C-module. -/
def absoluteComplexCohomologyIso (q : ℕ) :
    (coefficientDualComplex ℂ complexCoeff (absoluteOrdinary x d n hn)).homology q ≅
      (coefficientDualComplex ℂ complexCoeff (absoluteAdmissible x d n hn)).homology q :=
  letI := absolute_quasiIso x d n hn raw
  coefficientCohomologyIsoFromSplitCone ℂ complexCoeff (absoluteMap x d n hn) q

def relativeComplexCohomologyIso (q : ℕ) :
    (coefficientDualComplex ℂ complexCoeff (relativeOrdinary x d n hn)).homology q ≅
      (coefficientDualComplex ℂ complexCoeff (relativeAdmissible x d n hn)).homology q :=
  letI := relative_quasiIso x d n hn raw
  coefficientCohomologyIsoFromSplitCone ℂ complexCoeff (relativeMap x d n hn) q

@[simp] theorem absoluteCohomologyIso_original (E : ModuleCat ℚ) (q : ℕ) :
    (absoluteCohomologyIso x d n hn raw E q).hom =
      HomologicalComplex.homologyMap (dualMap (absoluteMap x d n hn) E) q := rfl

@[simp] theorem relativeCohomologyIso_original (E : ModuleCat ℚ) (q : ℕ) :
    (relativeCohomologyIso x d n hn raw E q).hom =
      HomologicalComplex.homologyMap (dualMap (relativeMap x d n hn) E) q := rfl

@[simp] theorem absoluteComplexCohomologyIso_original (q : ℕ) :
    (absoluteComplexCohomologyIso x d n hn raw q).hom =
      HomologicalComplex.homologyMap (coefficientDualMap ℂ complexCoeff (absoluteMap x d n hn)) q := rfl

@[simp] theorem relativeComplexCohomologyIso_original (q : ℕ) :
    (relativeComplexCohomologyIso x d n hn raw q).hom =
      HomologicalComplex.homologyMap (coefficientDualMap ℂ complexCoeff (relativeMap x d n hn)) q := rfl

omit raw in
theorem absolute_precomposition (E : ModuleCat ℚ) (q : ℕ)
    (a : (absoluteOrdinary x d n hn).X q ⟶ E) :
    ((dualMap (absoluteMap x d n hn) E).f q).hom a =
      (SSet.chainComplexMap (filledSmoothBoundaryInclusion x d n hn).right rationalCoeff).f q ≫ a := rfl

omit raw in
theorem relative_precomposition (E : ModuleCat ℚ) (q : ℕ)
    (a : (relativeOrdinary x d n hn).X q ⟶ E) :
    ((dualMap (relativeMap x d n hn) E).f q).hom a =
      (SC20.actual.carrier x d n hn).relativeComparison.f q ≫ a := rfl

omit raw in
theorem original_quotient :
    absoluteMap x d n hn ≫
      (TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)).chainComplexπ rationalCoeff =
      (filledSmoothBoundaryPair x d n hn).chainComplexπ rationalCoeff ≫ relativeMap x d n hn :=
  SC20.actual.smoothQuotient x d n hn

omit raw in
theorem original_complex_naturality :
    CurrentCoefficients.complexifyChain.map (relativeMap x d n hn) ≫
      (SC20.actual.carrier x d n hn).relativeComplex.hom =
      (SC20.actual.carrier x d n hn).smoothRelativeComplex.hom ≫
        SSetPair.chainComplexMap (filledSmoothBoundaryInclusion x d n hn) CurrentCoefficients.ccCoeff :=
  SC20.actual.complexNatural x d n hn

omit raw in
/-- The quotient forget direction is the original contravariant direction. -/
theorem original_relative_forget (q : ℕ)
    (a : RelativeCochain (TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)) q) :
    cochainPullback (filledSmoothBoundaryInclusion x d n hn).right q
        (relativeForget (TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)) q a) =
      relativeForget (filledSmoothBoundaryPair x d n hn) q
        ((relativeMap x d n hn).f q ≫ a) := by
  have h := congrArg (fun g => g.f q) (original_quotient x d n hn)
  change (absoluteMap x d n hn).f q ≫
      ((TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)).chainComplexπ rationalCoeff).f q =
    ((filledSmoothBoundaryPair x d n hn).chainComplexπ rationalCoeff).f q ≫
      (relativeMap x d n hn).f q at h
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun g => g ≫ a) h).trans (Category.assoc _ _ _))

end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD06

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open SC20Actual P022Homological
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

attribute [local irreducible] DR02OriginalRelativeZeroActualConsumer.rawSelected
set_option maxHeartbeats 250000

/-- The dependent comparison payload is stated on abstract chain parameters.
Actual AD06 instantiates these parameters with the unchanged original maps. -/
structure AD06ComparisonData {C D : ChainComplex (ModuleCat ℚ) ℕ} (f : C ⟶ D) where
  homology : ∀ q, C.homology q ≅ D.homology q
  homology_original : ∀ q, (homology q).hom = HomologicalComplex.homologyMap f q
  coneContraction : Homotopy (𝟙 (cone f)) 0
  chainEquivalence : HomotopyEquiv C D
  chainEquivalence_original : chainEquivalence.hom = f
  chainEquivalence_cone : chainEquivalence = coneHomotopyEquiv f coneContraction
  rationalCohomology : ∀ q,
    (dualComplex D rationalCoeff).homology q ≅ (dualComplex C rationalCoeff).homology q
  complexCohomology : ∀ q,
    (coefficientDualComplex ℂ complexCoeff D).homology q ≅
      (coefficientDualComplex ℂ complexCoeff C).homology q
  rationalCohomology_original : ∀ q, (rationalCohomology q).hom =
    HomologicalComplex.homologyMap (dualMap f rationalCoeff) q
  complexCohomology_original : ∀ q, (complexCohomology q).hom =
    HomologicalComplex.homologyMap (coefficientDualMap ℂ complexCoeff f) q

/-- A generic outer structure avoids regenerating dependent recursors on the
large retained geometric definitions. Its specialization below fixes every
carrier, map and proposition to the original AD06 data. -/
structure AD06DataCore (A R B : Type)
    (P04 P05 PC PQ PX PF : Prop) (PB : B → Prop) where
  originalAD04 : P04
  originalAD05 : P05
  selectedCover : PC
  absolute : A
  relative : R
  boundaryHomology : B
  boundaryHomology_original : PB boundaryHomology
  originalQuotient : PQ
  originalComplex : PX
  originalForget : PF

/-- The named bounded AD06 output is this exact structure specialization.
There is no replacement of any geometric, chain or cochain carrier. -/
abbrev AD06Data (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0<n)
    (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega) :=
  AD06DataCore
    (AD06ComparisonData (AD06.absoluteMap x d n hn))
    (AD06ComparisonData (AD06.relativeMap x d n hn))
    (∀ q, ((filledSmoothBoundaryPair x d n hn).left.chainComplex rationalCoeff).homology q ≅
      ((TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)).left.chainComplex rationalCoeff).homology q)
    (AD04Data x d n hn raw) AD05Data
    ((P023Actual.selection x d n hn raw).core.S =
        (DR02OriginalRelativeZeroActualConsumer.rawSelected x d n hn raw).S ∧
      (P023Actual.selection x d n hn raw).core.labels =
        (DR02OriginalRelativeZeroActualConsumer.rawSelected x d n hn raw).a)
    (AD06.absoluteMap x d n hn ≫
        (TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)).chainComplexπ rationalCoeff =
      (filledSmoothBoundaryPair x d n hn).chainComplexπ rationalCoeff ≫ AD06.relativeMap x d n hn)
    (CurrentCoefficients.complexifyChain.map (AD06.relativeMap x d n hn) ≫
        (SC20.actual.carrier x d n hn).relativeComplex.hom =
      (SC20.actual.carrier x d n hn).smoothRelativeComplex.hom ≫
        SSetPair.chainComplexMap (filledSmoothBoundaryInclusion x d n hn) CurrentCoefficients.ccCoeff)
    (∀ q (a : RelativeCochain (TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)) q),
      cochainPullback (filledSmoothBoundaryInclusion x d n hn).right q
          (relativeForget (TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)) q a) =
        relativeForget (filledSmoothBoundaryPair x d n hn) q
          ((AD06.relativeMap x d n hn).f q ≫ a))
    (fun boundaryHomology => ∀ q, (boundaryHomology q).hom =
      HomologicalComplex.homologyMap (AD06.boundaryMap x d n hn) q)

namespace AD06Data

section Projections
variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ} {hn : 0<n}
variable {raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega}

abbrev absoluteChainEquivalence (D : AD06Data x d n hn raw) := D.absolute.chainEquivalence
abbrev relativeChainEquivalence (D : AD06Data x d n hn raw) := D.relative.chainEquivalence
abbrev absoluteCone (D : AD06Data x d n hn raw) := D.absolute.coneContraction
abbrev relativeCone (D : AD06Data x d n hn raw) := D.relative.coneContraction
abbrev absoluteHomology (D : AD06Data x d n hn raw) := D.absolute.homology
abbrev relativeHomology (D : AD06Data x d n hn raw) := D.relative.homology
abbrev absoluteRationalCohomology (D : AD06Data x d n hn raw) := D.absolute.rationalCohomology
abbrev relativeRationalCohomology (D : AD06Data x d n hn raw) := D.relative.rationalCohomology
abbrev absoluteComplexCohomology (D : AD06Data x d n hn raw) := D.absolute.complexCohomology
abbrev relativeComplexCohomology (D : AD06Data x d n hn raw) := D.relative.complexCohomology
end Projections

/-- Every payload field is the already proved original-map output; no desired
comparison is supplied as an assumption to this actual constructor. -/
def actual (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega) :
    AD06Data x d n hn raw where
  originalAD04 := AD04Data.actual x d n hn raw
  originalAD05 := AD05Data.actual
  selectedCover := P022SelectedCells.original_selected_cover x d n hn raw
  absolute :=
    { homology := AD06.absoluteHomologyIso x d n hn raw
      homology_original := AD06.absoluteHomologyIso_original x d n hn raw
      coneContraction := AD06.absoluteSplitCone x d n hn raw
      chainEquivalence := AD06.absoluteChainEquivalence x d n hn raw
      chainEquivalence_original := rfl
      chainEquivalence_cone := rfl
      rationalCohomology := AD06.absoluteRationalCohomologyIso x d n hn raw
      complexCohomology := AD06.absoluteComplexCohomologyIso x d n hn raw
      rationalCohomology_original := fun _ => rfl
      complexCohomology_original := fun _ => rfl }
  relative :=
    { homology := AD06.relativeHomologyIso x d n hn raw
      homology_original := AD06.relativeHomologyIso_original x d n hn raw
      coneContraction := AD06.relativeSplitCone x d n hn raw
      chainEquivalence := AD06.relativeChainEquivalence x d n hn raw
      chainEquivalence_original := rfl
      chainEquivalence_cone := rfl
      rationalCohomology := AD06.relativeRationalCohomologyIso x d n hn raw
      complexCohomology := AD06.relativeComplexCohomologyIso x d n hn raw
      rationalCohomology_original := fun _ => rfl
      complexCohomology_original := fun _ => rfl }
  boundaryHomology := AD06.boundaryHomologyIso x d n hn raw
  boundaryHomology_original := fun _ => rfl
  originalQuotient := AD06.original_quotient x d n hn
  originalComplex := AD06.original_complex_naturality x d n hn
  originalForget := AD06.original_relative_forget x d n hn

end AD06Data

/-- Canonical bounded constructor for the original P022 registry row. -/
def actualAD06Data (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega) :
    AD06Data x d n hn raw := AD06Data.actual x d n hn raw

end KnotHolonomy.ContractRevision20261117.SourceForward0306
