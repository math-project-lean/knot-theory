import P023SelectedPairTransport

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
open Set CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P023Results
open SC20Actual P013Actual P023PairTransport P023Selected DR01 GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- Apply the original relative chain functor to a proved pair square. -/
theorem relative_chain_square {A B C D : SSetPair.{0}}
    {f : A ⟶ B} {g : B ⟶ C} {h : A ⟶ D} {k : D ⟶ C} (he : f ≫ g = h ≫ k) :
    SSetPair.chainComplexMap f rationalCoeff ≫ SSetPair.chainComplexMap g rationalCoeff =
      SSetPair.chainComplexMap h rationalCoeff ≫ SSetPair.chainComplexMap k rationalCoeff := by
  change ((SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map f ≫
      ((SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map g =
    ((SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map h ≫
      ((SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map k
  rw [← Functor.map_comp,he,Functor.map_comp]

/-- Apply the unchanged absolute chain functor to the same actual pair square. -/
theorem absolute_chain_square {A B C D : SSetPair.{0}}
    {f : A ⟶ B} {g : B ⟶ C} {h : A ⟶ D} {k : D ⟶ C} (he : f ≫ g = h ≫ k) :
    SSet.chainComplexMap f.right rationalCoeff ≫ SSet.chainComplexMap g.right rationalCoeff =
      SSet.chainComplexMap h.right rationalCoeff ≫ SSet.chainComplexMap k.right rationalCoeff := by
  change ((SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map f.right ≫
      ((SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map g.right =
    ((SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map h.right ≫
      ((SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map k.right
  rw [← Functor.map_comp,← Functor.map_comp]
  congr 1
  exact congrArg (fun z => z.right) he

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (S : (range (inclusion (actualBoundary x d n hn) true)) → Set (ActualAuxiliaryDouble x d n hn)) (a : Finset (range (inclusion (actualBoundary x d n hn) true))) (hS : ∀ p, IsOpen (S p))
    (J : Set (range (inclusion (actualBoundary x d n hn) true))) (hJa : J ⊆ (↑a : Set (range (inclusion (actualBoundary x d n hn) true))))

/-- Exact transport of the fixed original local pairs, their absolute and
relative chains, their actual π and comparison maps, and their restrictions.
Every map is named literally; the record makes no existential replacement. -/
structure SelectedTransportResults : Prop where
  filled_point : ∀ y : (actualIntersectionOpen x d n hn S a hS J hJa),
    DR03.localIntoCap x d n hn S a J (openToSelected x d n hn S a hS J hJa y) = y.val
  inverse_filled_point : ∀ y : DR03.selectedLocal x d n hn S a J,
    ((openToSelected x d n hn S a hS J hJa).symm y).val = DR03.localIntoCap x d n hn S a J y
  boundary_face : ∀ y : (actualIntersectionOpen x d n hn S a hS J hJa),
    openToSelected x d n hn S a hS J hJa y ∈ selectedFace x d n hn S a J ↔ y.val ∈ (actualBoundary x d n hn)
  ordinaryOpenSelectedIso_forward_inverse :
    (ordinaryOpenSelectedIso x d n hn S a hS J hJa).hom ≫ (ordinaryOpenSelectedIso x d n hn S a hS J hJa).inv = 𝟙 _
  ordinaryOpenSelectedIso_inverse_forward :
    (ordinaryOpenSelectedIso x d n hn S a hS J hJa).inv ≫ (ordinaryOpenSelectedIso x d n hn S a hS J hJa).hom = 𝟙 _
  admissibleOpenSelectedIso_forward_inverse :
    (admissibleOpenSelectedIso x d n hn S a hS J hJa).hom ≫ (admissibleOpenSelectedIso x d n hn S a hS J hJa).inv = 𝟙 _
  admissibleOpenSelectedIso_inverse_forward :
    (admissibleOpenSelectedIso x d n hn S a hS J hJa).inv ≫ (admissibleOpenSelectedIso x d n hn S a hS J hJa).hom = 𝟙 _
  ordinaryAbsoluteIso_forward_inverse :
    (ordinaryAbsoluteIso x d n hn S a hS J hJa).hom ≫ (ordinaryAbsoluteIso x d n hn S a hS J hJa).inv = 𝟙 _
  ordinaryAbsoluteIso_inverse_forward :
    (ordinaryAbsoluteIso x d n hn S a hS J hJa).inv ≫ (ordinaryAbsoluteIso x d n hn S a hS J hJa).hom = 𝟙 _
  admissibleAbsoluteIso_forward_inverse :
    (admissibleAbsoluteIso x d n hn S a hS J hJa).hom ≫ (admissibleAbsoluteIso x d n hn S a hS J hJa).inv = 𝟙 _
  admissibleAbsoluteIso_inverse_forward :
    (admissibleAbsoluteIso x d n hn S a hS J hJa).inv ≫ (admissibleAbsoluteIso x d n hn S a hS J hJa).hom = 𝟙 _
  ordinaryRelativeIso_forward_inverse :
    (ordinaryRelativeIso x d n hn S a hS J hJa).hom ≫ (ordinaryRelativeIso x d n hn S a hS J hJa).inv = 𝟙 _
  ordinaryRelativeIso_inverse_forward :
    (ordinaryRelativeIso x d n hn S a hS J hJa).inv ≫ (ordinaryRelativeIso x d n hn S a hS J hJa).hom = 𝟙 _
  admissibleRelativeIso_forward_inverse :
    (admissibleRelativeIso x d n hn S a hS J hJa).hom ≫ (admissibleRelativeIso x d n hn S a hS J hJa).inv = 𝟙 _
  admissibleRelativeIso_inverse_forward :
    (admissibleRelativeIso x d n hn S a hS J hJa).inv ≫ (admissibleRelativeIso x d n hn S a hS J hJa).hom = 𝟙 _
  inclusion_naturality :
    (admissibleOpenSelectedIso x d n hn S a hS J hJa).hom ≫
          selectedAdmissibleInclusion x d n hn S a J =
        P023LocalIntegration.originalAdmissibleInclusion x d n hn (actualIntersectionOpen x d n hn S a hS J hJa) ≫
          (ordinaryOpenSelectedIso x d n hn S a hS J hJa).hom
  inverse_inclusion_naturality :
    (admissibleOpenSelectedIso x d n hn S a hS J hJa).inv ≫
          P023LocalIntegration.originalAdmissibleInclusion x d n hn (actualIntersectionOpen x d n hn S a hS J hJa) =
        selectedAdmissibleInclusion x d n hn S a J ≫
          (ordinaryOpenSelectedIso x d n hn S a hS J hJa).inv
  ordinary_quotient_naturality :
    (ordinaryAbsoluteIso x d n hn S a hS J hJa).hom ≫
          (selectedOrdinaryPair x d n hn S a J).chainComplexπ rationalCoeff =
        (P023LocalIntegration.originalOrdinaryPair x d n hn (actualIntersectionOpen x d n hn S a hS J hJa)).chainComplexπ rationalCoeff ≫
          (ordinaryRelativeIso x d n hn S a hS J hJa).hom
  admissible_quotient_naturality :
    (admissibleAbsoluteIso x d n hn S a hS J hJa).hom ≫
          (selectedAdmissiblePair x d n hn S a J).chainComplexπ rationalCoeff =
        (P023LocalIntegration.originalPair x d n hn (actualIntersectionOpen x d n hn S a hS J hJa)).chainComplexπ rationalCoeff ≫
          (admissibleRelativeIso x d n hn S a hS J hJa).hom
  ordinary_inverse_quotient_naturality :
    (ordinaryAbsoluteIso x d n hn S a hS J hJa).inv ≫
          (P023LocalIntegration.originalOrdinaryPair x d n hn (actualIntersectionOpen x d n hn S a hS J hJa)).chainComplexπ rationalCoeff =
        (selectedOrdinaryPair x d n hn S a J).chainComplexπ rationalCoeff ≫
          (ordinaryRelativeIso x d n hn S a hS J hJa).inv
  admissible_inverse_quotient_naturality :
    (admissibleAbsoluteIso x d n hn S a hS J hJa).inv ≫
          (P023LocalIntegration.originalPair x d n hn (actualIntersectionOpen x d n hn S a hS J hJa)).chainComplexπ rationalCoeff =
        (selectedAdmissiblePair x d n hn S a J).chainComplexπ rationalCoeff ≫
          (admissibleRelativeIso x d n hn S a hS J hJa).inv
  comparison_naturality :
    (admissibleRelativeIso x d n hn S a hS J hJa).hom ≫
          selectedRelativeComparison x d n hn S a J =
        SSetPair.chainComplexMap (P023LocalIntegration.originalAdmissibleInclusion x d n hn (actualIntersectionOpen x d n hn S a hS J hJa)) rationalCoeff ≫
          (ordinaryRelativeIso x d n hn S a hS J hJa).hom
  inverse_comparison_naturality :
    (admissibleRelativeIso x d n hn S a hS J hJa).inv ≫
          SSetPair.chainComplexMap (P023LocalIntegration.originalAdmissibleInclusion x d n hn (actualIntersectionOpen x d n hn S a hS J hJa)) rationalCoeff =
        selectedRelativeComparison x d n hn S a J ≫
          (ordinaryRelativeIso x d n hn S a hS J hJa).inv
  ordinary_intoCap :
    (ordinaryOpenSelectedIso x d n hn S a hS J hJa).hom ≫
          selectedIntoCapOrdinary x d n hn S a J =
        P023LocalIntegration.originalIntoCapOrdinary x d n hn
          (actualIntersectionOpen x d n hn S a hS J hJa)
  admissible_intoCap :
    (admissibleOpenSelectedIso x d n hn S a hS J hJa).hom ≫
          selectedIntoCapAdmissible x d n hn S a J =
        P023LocalIntegration.originalIntoCap x d n hn
          (actualIntersectionOpen x d n hn S a hS J hJa)
  global_comparison_naturality :
    (admissibleRelativeIso x d n hn S a hS J hJa).hom ≫
          SSetPair.chainComplexMap (selectedIntoCapAdmissible x d n hn S a J) rationalCoeff ≫
          (SC20.actual.carrier x d n hn).relativeComparison =
        SSetPair.chainComplexMap
          (P023LocalIntegration.originalAdmissibleInclusion x d n hn
            (actualIntersectionOpen x d n hn S a hS J hJa)) rationalCoeff ≫
          (ordinaryRelativeIso x d n hn S a hS J hJa).hom ≫
          SSetPair.chainComplexMap (selectedIntoCapOrdinary x d n hn S a J) rationalCoeff
  absolute_comparison :
    (admissibleAbsoluteIso x d n hn S a hS J hJa).hom ≫
      SSet.chainComplexMap (selectedAdmissibleInclusion x d n hn S a J).right rationalCoeff =
      SSet.chainComplexMap (P023LocalIntegration.originalAdmissibleInclusion x d n hn (actualIntersectionOpen x d n hn S a hS J hJa)).right rationalCoeff ≫
        (ordinaryAbsoluteIso x d n hn S a hS J hJa).hom
  inverse_absolute_comparison :
    (admissibleAbsoluteIso x d n hn S a hS J hJa).inv ≫
      SSet.chainComplexMap (P023LocalIntegration.originalAdmissibleInclusion x d n hn (actualIntersectionOpen x d n hn S a hS J hJa)).right rationalCoeff =
      SSet.chainComplexMap (selectedAdmissibleInclusion x d n hn S a J).right rationalCoeff ≫
        (ordinaryAbsoluteIso x d n hn S a hS J hJa).inv
  open_antitone : ∀ (K : Set (range (inclusion (actualBoundary x d n hn) true))) (hKa : K ⊆ (↑a : Set (range (inclusion (actualBoundary x d n hn) true)))) (_hJK : J ⊆ K),
    actualIntersectionOpen x d n hn S a hS K hKa ≤ (actualIntersectionOpen x d n hn S a hS J hJa)
  ordinary_restriction_naturality : ∀ (K : Set (range (inclusion (actualBoundary x d n hn) true))) (hKa : K ⊆ (↑a : Set (range (inclusion (actualBoundary x d n hn) true)))) (hJK : J ⊆ K),
    P023LocalIntegration.originalRestrictionOrdinary x d n hn
            (actualIntersectionOpen x d n hn S a hS J hJa)
            (actualIntersectionOpen x d n hn S a hS K hKa)
            (P023PairTransport.open_antitone x d n hn S a hS J K hJa hKa hJK) ≫
          (ordinaryOpenSelectedIso x d n hn S a hS J hJa).hom =
        (ordinaryOpenSelectedIso x d n hn S a hS K hKa).hom ≫
          selectedRestrictionOrdinary x d n hn S a hJK
  admissible_restriction_naturality : ∀ (K : Set (range (inclusion (actualBoundary x d n hn) true))) (hKa : K ⊆ (↑a : Set (range (inclusion (actualBoundary x d n hn) true)))) (hJK : J ⊆ K),
    P023LocalIntegration.originalRestriction x d n hn
            (actualIntersectionOpen x d n hn S a hS J hJa)
            (actualIntersectionOpen x d n hn S a hS K hKa)
            (P023PairTransport.open_antitone x d n hn S a hS J K hJa hKa hJK) ≫
          (admissibleOpenSelectedIso x d n hn S a hS J hJa).hom =
        (admissibleOpenSelectedIso x d n hn S a hS K hKa).hom ≫
          selectedRestrictionAdmissible x d n hn S a hJK
  ordinary_relative_restriction : ∀ (K : Set (range (inclusion (actualBoundary x d n hn) true))) (hKa : K ⊆ (↑a : Set (range (inclusion (actualBoundary x d n hn) true)))) (hJK : J ⊆ K),
    SSetPair.chainComplexMap (P023LocalIntegration.originalRestrictionOrdinary x d n hn (actualIntersectionOpen x d n hn S a hS J hJa)
        (actualIntersectionOpen x d n hn S a hS K hKa)
        (P023PairTransport.open_antitone x d n hn S a hS J K hJa hKa hJK)) rationalCoeff ≫
      (ordinaryRelativeIso x d n hn S a hS J hJa).hom =
      (ordinaryRelativeIso x d n hn S a hS K hKa).hom ≫
        SSetPair.chainComplexMap (selectedRestrictionOrdinary x d n hn S a hJK) rationalCoeff
  ordinary_absolute_restriction : ∀ (K : Set (range (inclusion (actualBoundary x d n hn) true))) (hKa : K ⊆ (↑a : Set (range (inclusion (actualBoundary x d n hn) true)))) (hJK : J ⊆ K),
    SSet.chainComplexMap (P023LocalIntegration.originalRestrictionOrdinary x d n hn (actualIntersectionOpen x d n hn S a hS J hJa)
        (actualIntersectionOpen x d n hn S a hS K hKa)
        (P023PairTransport.open_antitone x d n hn S a hS J K hJa hKa hJK)).right rationalCoeff ≫
      (ordinaryAbsoluteIso x d n hn S a hS J hJa).hom =
      (ordinaryAbsoluteIso x d n hn S a hS K hKa).hom ≫
        SSet.chainComplexMap (selectedRestrictionOrdinary x d n hn S a hJK).right rationalCoeff
  admissible_relative_restriction : ∀ (K : Set (range (inclusion (actualBoundary x d n hn) true))) (hKa : K ⊆ (↑a : Set (range (inclusion (actualBoundary x d n hn) true)))) (hJK : J ⊆ K),
    SSetPair.chainComplexMap (P023LocalIntegration.originalRestriction x d n hn (actualIntersectionOpen x d n hn S a hS J hJa)
        (actualIntersectionOpen x d n hn S a hS K hKa)
        (P023PairTransport.open_antitone x d n hn S a hS J K hJa hKa hJK)) rationalCoeff ≫
      (admissibleRelativeIso x d n hn S a hS J hJa).hom =
      (admissibleRelativeIso x d n hn S a hS K hKa).hom ≫
        SSetPair.chainComplexMap (selectedRestrictionAdmissible x d n hn S a hJK) rationalCoeff
  admissible_absolute_restriction : ∀ (K : Set (range (inclusion (actualBoundary x d n hn) true))) (hKa : K ⊆ (↑a : Set (range (inclusion (actualBoundary x d n hn) true)))) (hJK : J ⊆ K),
    SSet.chainComplexMap (P023LocalIntegration.originalRestriction x d n hn (actualIntersectionOpen x d n hn S a hS J hJa)
        (actualIntersectionOpen x d n hn S a hS K hKa)
        (P023PairTransport.open_antitone x d n hn S a hS J K hJa hKa hJK)).right rationalCoeff ≫
      (admissibleAbsoluteIso x d n hn S a hS J hJa).hom =
      (admissibleAbsoluteIso x d n hn S a hS K hKa).hom ≫
        SSet.chainComplexMap (selectedRestrictionAdmissible x d n hn S a hJK).right rationalCoeff

/-- All transport fields are the actual original maps and theorems. -/
def actualSelectedTransportResults : SelectedTransportResults x d n hn S a hS J hJa where
  filled_point := openToSelected_intoCap x d n hn S a hS J hJa
  inverse_filled_point := openToSelected_symm_intoCap x d n hn S a hS J hJa
  boundary_face := openToSelected_face x d n hn S a hS J hJa
  ordinaryOpenSelectedIso_forward_inverse := (ordinaryOpenSelectedIso x d n hn S a hS J hJa).hom_inv_id
  ordinaryOpenSelectedIso_inverse_forward := (ordinaryOpenSelectedIso x d n hn S a hS J hJa).inv_hom_id
  admissibleOpenSelectedIso_forward_inverse := (admissibleOpenSelectedIso x d n hn S a hS J hJa).hom_inv_id
  admissibleOpenSelectedIso_inverse_forward := (admissibleOpenSelectedIso x d n hn S a hS J hJa).inv_hom_id
  ordinaryAbsoluteIso_forward_inverse := (ordinaryAbsoluteIso x d n hn S a hS J hJa).hom_inv_id
  ordinaryAbsoluteIso_inverse_forward := (ordinaryAbsoluteIso x d n hn S a hS J hJa).inv_hom_id
  admissibleAbsoluteIso_forward_inverse := (admissibleAbsoluteIso x d n hn S a hS J hJa).hom_inv_id
  admissibleAbsoluteIso_inverse_forward := (admissibleAbsoluteIso x d n hn S a hS J hJa).inv_hom_id
  ordinaryRelativeIso_forward_inverse := (ordinaryRelativeIso x d n hn S a hS J hJa).hom_inv_id
  ordinaryRelativeIso_inverse_forward := (ordinaryRelativeIso x d n hn S a hS J hJa).inv_hom_id
  admissibleRelativeIso_forward_inverse := (admissibleRelativeIso x d n hn S a hS J hJa).hom_inv_id
  admissibleRelativeIso_inverse_forward := (admissibleRelativeIso x d n hn S a hS J hJa).inv_hom_id
  inclusion_naturality := P023PairTransport.inclusion_naturality x d n hn S a hS J hJa
  inverse_inclusion_naturality := P023PairTransport.inverse_inclusion_naturality x d n hn S a hS J hJa
  ordinary_quotient_naturality := P023PairTransport.ordinary_quotient_naturality x d n hn S a hS J hJa
  admissible_quotient_naturality := P023PairTransport.admissible_quotient_naturality x d n hn S a hS J hJa
  ordinary_inverse_quotient_naturality := P023PairTransport.ordinary_inverse_quotient_naturality x d n hn S a hS J hJa
  admissible_inverse_quotient_naturality := P023PairTransport.admissible_inverse_quotient_naturality x d n hn S a hS J hJa
  comparison_naturality := P023PairTransport.comparison_naturality x d n hn S a hS J hJa
  inverse_comparison_naturality := P023PairTransport.inverse_comparison_naturality x d n hn S a hS J hJa
  ordinary_intoCap := P023PairTransport.ordinary_intoCap x d n hn S a hS J hJa
  admissible_intoCap := P023PairTransport.admissible_intoCap x d n hn S a hS J hJa
  global_comparison_naturality := P023PairTransport.global_comparison_naturality x d n hn S a hS J hJa
  absolute_comparison := absolute_chain_square
    (P023PairTransport.inclusion_naturality x d n hn S a hS J hJa)
  inverse_absolute_comparison := absolute_chain_square
    (P023PairTransport.inverse_inclusion_naturality x d n hn S a hS J hJa)
  open_antitone := fun K hKa hJK => P023PairTransport.open_antitone x d n hn S a hS J K hJa hKa hJK
  ordinary_restriction_naturality := fun K hKa hJK => P023PairTransport.ordinary_restriction_naturality x d n hn S a hS J K hJa hKa hJK
  admissible_restriction_naturality := fun K hKa hJK => P023PairTransport.admissible_restriction_naturality x d n hn S a hS J K hJa hKa hJK
  ordinary_relative_restriction := fun K hKa hJK => relative_chain_square
    (P023PairTransport.ordinary_restriction_naturality x d n hn S a hS J K hJa hKa hJK)
  ordinary_absolute_restriction := fun K hKa hJK => absolute_chain_square
    (P023PairTransport.ordinary_restriction_naturality x d n hn S a hS J K hJa hKa hJK)
  admissible_relative_restriction := fun K hKa hJK => relative_chain_square
    (P023PairTransport.admissible_restriction_naturality x d n hn S a hS J K hJa hKa hJK)
  admissible_absolute_restriction := fun K hKa hJK => absolute_chain_square
    (P023PairTransport.admissible_restriction_naturality x d n hn S a hS J K hJa hKa hJK)

#print axioms relative_chain_square
#print axioms absolute_chain_square
#print axioms actualSelectedTransportResults
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P023Results
