import P013ActualLocalAdmissible

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

open Set Function CategoryTheory Opposite Manifold
open scoped Topology ContDiff Manifold Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P013Actual
open GC01 SC20Actual
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "B" => actualBoundary x d n hn
local notation "M" => ActualAuxiliaryDouble x d n hn
local notation "F" => range (inclusion B true)
local notation "U" => range (actualInteriorInclusion x d n hn)

/-- The original double's positive-copy relative face is exactly the
original filled boundary under the literal projection. -/
theorem projection_boundary_iff (m : M) (hm : m ∈ F) :
    projection B m ∈ filledBoundary x d n hn ↔ m ∈ F \ U := by
  obtain ⟨u,rfl⟩ := hm
  have hInterior : inclusion B true u ∈ U ↔ u ∈ capInteriorOpen x d n hn := by
    constructor
    · rintro ⟨v,hv⟩
      have he : v.val = u := inclusion_injective B true hv
      exact he ▸ v.property
    · intro hu
      exact ⟨⟨u,hu⟩,rfl⟩
  change u ∉ capInteriorOpen x d n hn ↔ inclusion B true u ∈ F ∧ inclusion B true u ∉ U
  rw [hInterior]
  exact (and_iff_right (mem_range_self u)).symm

/-- This is the original selected local face, with its unchanged subtype. -/
def selectedFace (S : F → Set M) (a : Finset F) (J : Set F) :
    Set (DR03.selectedLocal x d n hn S a J) := {y | y.val.val ∈ F \ U}

abbrev selectedTopPair (S : F → Set M) (a : Finset F) (J : Set F) : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of (DR03.selectedLocal x d n hn S a J))
    (selectedFace x d n hn S a J)

abbrev selectedOrdinaryPair (S : F → Set M) (a : Finset F) (J : Set F) : SSetPair.{0} :=
  TopPair.toSSetPair.obj (selectedTopPair x d n hn S a J)

abbrev selectedAdmissiblePair (S : F → Set M) (a : Finset F) (J : Set F) : SSetPair.{0} :=
  localSmoothPair x d n hn (selectedFace x d n hn S a J)
    (DR03.localIntoCap x d n hn S a J).hom

/-- The actual local map lands in the original filled boundary on precisely
the original selected relative face. -/
theorem localIntoCap_boundary_iff (S : F → Set M) (a : Finset F) (J : Set F)
    (y : DR03.selectedLocal x d n hn S a J) :
    DR03.localIntoCap x d n hn S a J y ∈ filledBoundary x d n hn ↔
      y ∈ selectedFace x d n hn S a J :=
  projection_boundary_iff x d n hn y.val.val y.val.property

def selectedIntoCapPair (S : F → Set M) (a : Finset F) (J : Set F) :
    selectedTopPair x d n hn S a J ⟶ filledBoundaryPair x d n hn :=
  TopPair.ofSubsetMap (DR03.localIntoCap x d n hn S a J)
    (fun y hy => (localIntoCap_boundary_iff x d n hn S a J y).2 hy)

def selectedIntoCapOrdinary (S : F → Set M) (a : Finset F) (J : Set F) :
    selectedOrdinaryPair x d n hn S a J ⟶
      TopPair.toSSetPair.obj (filledBoundaryPair x d n hn) :=
  TopPair.toSSetPair.map (selectedIntoCapPair x d n hn S a J)

theorem selectedIntoCap_preserves (S : F → Set M) (a : Finset F) (J : Set F) :
    localSmooth x d n hn (DR03.localIntoCap x d n hn S a J).hom ≤
      (filledSmoothSingular x d n hn).preimage (selectedIntoCapOrdinary x d n hn S a J).right :=
  le_refl _

/-- Restriction is the literal original SSetPair restriction by the preimage
of the fixed SC20 admissible species. -/
def selectedIntoCapAdmissible (S : F → Set M) (a : Finset F) (J : Set F) :
    selectedAdmissiblePair x d n hn S a J ⟶ filledSmoothBoundaryPair x d n hn :=
  SSetPair.restrictMap (selectedIntoCapOrdinary x d n hn S a J)
    (selectedIntoCap_preserves x d n hn S a J)

def selectedAdmissibleInclusion (S : F → Set M) (a : Finset F) (J : Set F) :
    selectedAdmissiblePair x d n hn S a J ⟶ selectedOrdinaryPair x d n hn S a J :=
  (selectedOrdinaryPair x d n hn S a J).restrictι
    (localSmooth x d n hn (DR03.localIntoCap x d n hn S a J).hom)

theorem selectedIntoCap_inclusion (S : F → Set M) (a : Finset F) (J : Set F) :
    selectedIntoCapAdmissible x d n hn S a J ≫ filledSmoothBoundaryInclusion x d n hn =
      selectedAdmissibleInclusion x d n hn S a J ≫ selectedIntoCapOrdinary x d n hn S a J :=
  SSetPair.restrictMap_comp_restrictι _ _

abbrev selectedRelativeComparison (S : F → Set M) (a : Finset F) (J : Set F) :=
  SSetPair.chainComplexMap (selectedAdmissibleInclusion x d n hn S a J) rationalCoeff

theorem selectedOrdinary_quotient_naturality (S : F → Set M) (a : Finset F) (J : Set F) :
    SSet.chainComplexMap (selectedIntoCapOrdinary x d n hn S a J).right rationalCoeff ≫
      (TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)).chainComplexπ rationalCoeff =
    (selectedOrdinaryPair x d n hn S a J).chainComplexπ rationalCoeff ≫
      SSetPair.chainComplexMap (selectedIntoCapOrdinary x d n hn S a J) rationalCoeff :=
  SSetPair.chainComplexπ_naturality rationalCoeff _

theorem selectedAdmissible_quotient_naturality (S : F → Set M) (a : Finset F) (J : Set F) :
    SSet.chainComplexMap (selectedIntoCapAdmissible x d n hn S a J).right rationalCoeff ≫
      (filledSmoothBoundaryPair x d n hn).chainComplexπ rationalCoeff =
    (selectedAdmissiblePair x d n hn S a J).chainComplexπ rationalCoeff ≫
      SSetPair.chainComplexMap (selectedIntoCapAdmissible x d n hn S a J) rationalCoeff :=
  SSetPair.chainComplexπ_naturality rationalCoeff _

theorem selectedComparison_quotient (S : F → Set M) (a : Finset F) (J : Set F) :
    SSet.chainComplexMap (selectedAdmissibleInclusion x d n hn S a J).right rationalCoeff ≫
      (selectedOrdinaryPair x d n hn S a J).chainComplexπ rationalCoeff =
    (selectedAdmissiblePair x d n hn S a J).chainComplexπ rationalCoeff ≫
      selectedRelativeComparison x d n hn S a J :=
  SSetPair.chainComplexπ_naturality rationalCoeff _

/-- The local comparison commutes with the actual original global relative
comparison. Both paths preserve the same simplex and filled support. -/
theorem selectedComparison_naturality (S : F → Set M) (a : Finset F) (J : Set F) :
    SSetPair.chainComplexMap (selectedIntoCapAdmissible x d n hn S a J) rationalCoeff ≫
      (SC20.actual.carrier x d n hn).relativeComparison =
    selectedRelativeComparison x d n hn S a J ≫
      SSetPair.chainComplexMap (selectedIntoCapOrdinary x d n hn S a J) rationalCoeff := by
  change ((SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map _ ≫
      ((SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map _ =
    ((SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map _ ≫
      ((SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map _
  rw [← Functor.map_comp,selectedIntoCap_inclusion,Functor.map_comp]

/-- Original AD01's quotient identity, composed with the actual local smooth
inclusion and descended through the original local quotient. -/
theorem selectedLocalQuotientAD01 (S : F → Set M) (a : Finset F) (J : Set F) :
    SSet.chainComplexMap (selectedIntoCapAdmissible x d n hn S a J).right rationalCoeff ≫
      SSet.chainComplexMap (filledSmoothBoundaryInclusion x d n hn).right rationalCoeff ≫
      (TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)).chainComplexπ rationalCoeff =
    (selectedAdmissiblePair x d n hn S a J).chainComplexπ rationalCoeff ≫
      SSetPair.chainComplexMap (selectedIntoCapAdmissible x d n hn S a J) rationalCoeff ≫
      (SC20.actual.carrier x d n hn).relativeComparison := by
  rw [AD01Data.actual.original_quotient x d n hn,← Category.assoc,
    selectedAdmissible_quotient_naturality,Category.assoc]

/-- The same local diagram invokes the literal SC20 global producer formula. -/
theorem selectedLocalQuotientSC20 (S : F → Set M) (a : Finset F) (J : Set F) :
    SSet.chainComplexMap (selectedIntoCapAdmissible x d n hn S a J).right rationalCoeff ≫
      SSet.chainComplexMap (filledSmoothBoundaryInclusion x d n hn).right rationalCoeff ≫
      (TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)).chainComplexπ rationalCoeff =
    (selectedAdmissiblePair x d n hn S a J).chainComplexπ rationalCoeff ≫
      SSetPair.chainComplexMap (selectedIntoCapAdmissible x d n hn S a J) rationalCoeff ≫
      (SC20.actual.carrier x d n hn).relativeComparison := by
  rw [SC20.actual.smoothQuotient x d n hn,← Category.assoc,
    selectedAdmissible_quotient_naturality,Category.assoc]

def selectedRestrictionPair (S : F → Set M) (a : Finset F) {J K : Set F} (hJK : J ⊆ K) :
    selectedTopPair x d n hn S a K ⟶ selectedTopPair x d n hn S a J :=
  TopPair.ofSubsetMap (DR03.localRestriction x d n hn S a hJK) (fun _ hy => hy)

def selectedRestrictionOrdinary (S : F → Set M) (a : Finset F) {J K : Set F} (hJK : J ⊆ K) :
    selectedOrdinaryPair x d n hn S a K ⟶ selectedOrdinaryPair x d n hn S a J :=
  TopPair.toSSetPair.map (selectedRestrictionPair x d n hn S a hJK)

theorem selectedRestriction_preserves (S : F → Set M) (a : Finset F) {J K : Set F} (hJK : J ⊆ K) :
    localSmooth x d n hn (DR03.localIntoCap x d n hn S a K).hom ≤
      (localSmooth x d n hn (DR03.localIntoCap x d n hn S a J).hom).preimage
        (selectedRestrictionOrdinary x d n hn S a hJK).right := by
  intro k s hs
  exact hs

/-- Original local restriction, restricted to exactly the same admissible
species at source and target. -/
def selectedRestrictionAdmissible (S : F → Set M) (a : Finset F) {J K : Set F} (hJK : J ⊆ K) :
    selectedAdmissiblePair x d n hn S a K ⟶ selectedAdmissiblePair x d n hn S a J :=
  SSetPair.restrictMap (selectedRestrictionOrdinary x d n hn S a hJK)
    (selectedRestriction_preserves x d n hn S a hJK)

theorem selectedRestriction_inclusion (S : F → Set M) (a : Finset F) {J K : Set F} (hJK : J ⊆ K) :
    selectedRestrictionAdmissible x d n hn S a hJK ≫ selectedAdmissibleInclusion x d n hn S a J =
    selectedAdmissibleInclusion x d n hn S a K ≫ selectedRestrictionOrdinary x d n hn S a hJK :=
  SSetPair.restrictMap_comp_restrictι _ _

theorem selectedRestriction_comparison (S : F → Set M) (a : Finset F) {J K : Set F} (hJK : J ⊆ K) :
    SSetPair.chainComplexMap (selectedRestrictionAdmissible x d n hn S a hJK) rationalCoeff ≫
      selectedRelativeComparison x d n hn S a J =
    selectedRelativeComparison x d n hn S a K ≫
      SSetPair.chainComplexMap (selectedRestrictionOrdinary x d n hn S a hJK) rationalCoeff := by
  change ((SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map _ ≫
      ((SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map _ =
    ((SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map _ ≫
      ((SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map _
  rw [← Functor.map_comp,selectedRestriction_inclusion,Functor.map_comp]

theorem selectedRestriction_d (S : F → Set M) (a : Finset F) {J K : Set F} (hJK : J ⊆ K)
    (k l : ℕ) :
    (SSetPair.chainComplexMap (selectedRestrictionAdmissible x d n hn S a hJK) rationalCoeff).f k ≫
      ((selectedAdmissiblePair x d n hn S a J).chainComplex rationalCoeff).d k l =
    ((selectedAdmissiblePair x d n hn S a K).chainComplex rationalCoeff).d k l ≫
      (SSetPair.chainComplexMap (selectedRestrictionAdmissible x d n hn S a hJK) rationalCoeff).f l :=
  (SSetPair.chainComplexMap (selectedRestrictionAdmissible x d n hn S a hJK) rationalCoeff).comm k l

#print axioms projection_boundary_iff
#print axioms selectedIntoCap_inclusion
#print axioms selectedComparison_naturality
#print axioms selectedLocalQuotientAD01
#print axioms selectedLocalQuotientSC20
#print axioms selectedRestriction_comparison
#print axioms selectedRestriction_d
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P013Actual
