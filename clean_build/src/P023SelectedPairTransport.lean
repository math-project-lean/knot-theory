import P023SelectedCarrier
import P023LocalCochains
import P023LocalIntegrationOriginalMaps

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

open Set CategoryTheory CategoryTheory.Limits Opposite Topology
open scoped Topology Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P023PairTransport
open SC20Actual P013Actual P013Local
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

section Generic
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (E : Set X) (F : Set Y) (e : X ≃ₜ Y)
    (hface : ∀ y, e y ∈ F ↔ y ∈ E)

def topForward : TopPair.ofSubset (X := TopCat.of X) E ⟶
    TopPair.ofSubset (X := TopCat.of Y) F :=
  TopPair.ofSubsetMap (TopCat.ofHom (⟨e, e.continuous⟩ : C(X, Y))) (fun y hy => (hface y).2 hy)

def topBackward : TopPair.ofSubset (X := TopCat.of Y) F ⟶
    TopPair.ofSubset (X := TopCat.of X) E :=
  TopPair.ofSubsetMap (TopCat.ofHom (⟨e.symm, e.symm.continuous⟩ : C(Y, X))) (fun y hy => by
    apply (hface (e.symm y)).1
    simpa only [e.apply_symm_apply] using hy)

theorem topForward_backward :
    topForward E F e hface ≫ topBackward E F e hface = 𝟙 _ := by
  unfold topForward topBackward
  rw [← TopPair.ofSubsetMap_comp _ _ _ _ (by
    intro y hy
    change e.symm (e y) ∈ E
    simpa only [e.symm_apply_apply] using hy)]
  have hi : TopCat.ofHom (⟨e, e.continuous⟩ : C(X, Y)) ≫ TopCat.ofHom (⟨e.symm, e.symm.continuous⟩ : C(Y, X)) =
      𝟙 (TopCat.of X) := by
    ext y
    exact e.symm_apply_apply y
  simp only [hi, TopPair.ofSubsetMap_id]

theorem topBackward_forward :
    topBackward E F e hface ≫ topForward E F e hface = 𝟙 _ := by
  unfold topForward topBackward
  rw [← TopPair.ofSubsetMap_comp _ _ _ _ (by
    intro y hy
    change e (e.symm y) ∈ F
    simpa only [e.apply_symm_apply] using hy)]
  have hi : TopCat.ofHom (⟨e.symm, e.symm.continuous⟩ : C(Y, X)) ≫ TopCat.ofHom (⟨e, e.continuous⟩ : C(X, Y)) =
      𝟙 (TopCat.of Y) := by
    ext y
    exact e.apply_symm_apply y
  simp only [hi, TopPair.ofSubsetMap_id]

def topIso : TopPair.ofSubset (X := TopCat.of X) E ≅ TopPair.ofSubset (X := TopCat.of Y) F where
  hom := topForward E F e hface
  inv := topBackward E F e hface
  hom_inv_id := topForward_backward E F e hface
  inv_hom_id := topBackward_forward E F e hface

def ordinaryIso : ordinarySSetPair E ≅ ordinarySSetPair F :=
  TopPair.toSSetPair.mapIso (topIso E F e hface)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    (ιX : C(X,Filled x d n)) (ιY : C(Y,Filled x d n))
    (hcap : ∀ y, ιY (e y) = ιX y)

include hcap in
theorem forward_preserves :
    localSmooth x d n hn ιX ≤
      (localSmooth x d n hn ιY).preimage (ordinaryIso E F e hface).hom.right := by
  intro a s hs
  have he : TopCat.ofHom (⟨e, e.continuous⟩ : C(X, Y)) ≫ TopCat.ofHom ιY = TopCat.ofHom ιX := by
    ext y
    exact hcap y
  change ((TopCat.toSSet.map (TopCat.ofHom (⟨e, e.continuous⟩ : C(X, Y))) ≫
    TopCat.toSSet.map (TopCat.ofHom ιY)).app a) s ∈ (filledSmoothSingular x d n hn).obj a
  rw [← Functor.map_comp, he]
  exact hs

include hcap in
theorem backward_preserves :
    localSmooth x d n hn ιY ≤
      (localSmooth x d n hn ιX).preimage (ordinaryIso E F e hface).inv.right := by
  intro a s hs
  have he : TopCat.ofHom (⟨e.symm, e.symm.continuous⟩ : C(Y, X)) ≫ TopCat.ofHom ιX = TopCat.ofHom ιY := by
    ext y
    exact (hcap (e.symm y)).symm.trans (congrArg ιY (e.apply_symm_apply y))
  change ((TopCat.toSSet.map (TopCat.ofHom (⟨e.symm, e.symm.continuous⟩ : C(Y, X))) ≫
    TopCat.toSSet.map (TopCat.ofHom ιX)).app a) s ∈ (filledSmoothSingular x d n hn).obj a
  rw [← Functor.map_comp, he]
  exact hs

/-- Only the original SC20 preimage species is restricted; all underlying
simplex maps are the literal maps of the same carrier homeomorphism. -/
def admissibleIso : localSmoothPair x d n hn E ιX ≅ localSmoothPair x d n hn F ιY where
  hom := SSetPair.restrictMap (ordinaryIso E F e hface).hom
    (forward_preserves E F e hface x d n hn ιX ιY hcap)
  inv := SSetPair.restrictMap (ordinaryIso E F e hface).inv
    (backward_preserves E F e hface x d n hn ιX ιY hcap)
  hom_inv_id := by
    simp only [SSetPair.restrictMap_comp, Iso.hom_inv_id, SSetPair.restrictMap_id]
  inv_hom_id := by
    simp only [SSetPair.restrictMap_comp, Iso.inv_hom_id, SSetPair.restrictMap_id]

theorem admissibleIso_inclusion :
    (admissibleIso E F e hface x d n hn ιX ιY hcap).hom ≫
      (ordinarySSetPair F).restrictι (localSmooth x d n hn ιY) =
    (ordinarySSetPair E).restrictι (localSmooth x d n hn ιX) ≫
      (ordinaryIso E F e hface).hom :=
  SSetPair.restrictMap_comp_restrictι _
    (forward_preserves E F e hface x d n hn ιX ιY hcap)

theorem admissibleIso_inverse_inclusion :
    (admissibleIso E F e hface x d n hn ιX ιY hcap).inv ≫
      (ordinarySSetPair E).restrictι (localSmooth x d n hn ιX) =
    (ordinarySSetPair F).restrictι (localSmooth x d n hn ιY) ≫
      (ordinaryIso E F e hface).inv :=
  SSetPair.restrictMap_comp_restrictι _
    (backward_preserves E F e hface x d n hn ιX ιY hcap)

end Generic

/-- The absolute carrier isomorphism belonging to a pair isomorphism. -/
def rightIso {P Q : SSetPair.{0}} (e : P ≅ Q) : P.right ≅ Q.right where
  hom := e.hom.right
  inv := e.inv.right
  hom_inv_id := by
    change (e.hom ≫ e.inv).right = (𝟙 P : P ⟶ P).right
    rw [e.hom_inv_id]
  inv_hom_id := by
    change (e.inv ≫ e.hom).right = (𝟙 Q : Q ⟶ Q).right
    rw [e.inv_hom_id]

def relativeChainIso {P Q : SSetPair.{0}} (e : P ≅ Q) :
    P.chainComplex rationalCoeff ≅ Q.chainComplex rationalCoeff :=
  ((SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).mapIso e

def absoluteChainIso {P Q : SSetPair.{0}} (e : P ≅ Q) :
    P.right.chainComplex rationalCoeff ≅ Q.right.chainComplex rationalCoeff :=
  ((SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).mapIso (rightIso e)

section Selected
open GC01 DR01 P023Selected
open SourceCapBranchedCarrier SourceActualCapInteriorModel
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (S : (range (inclusion (actualBoundary x d n hn) true)) → Set (ActualAuxiliaryDouble x d n hn)) (a : Finset (range (inclusion (actualBoundary x d n hn) true))) (hS : ∀ p, IsOpen (S p))
    (J : Set (range (inclusion (actualBoundary x d n hn) true))) (hJa : J ⊆ (↑a : Set (range (inclusion (actualBoundary x d n hn) true))))

def ordinaryOpenSelectedIso :
    P023LocalIntegration.originalOrdinaryPair x d n hn (actualIntersectionOpen x d n hn S a hS J hJa) ≅ selectedOrdinaryPair x d n hn S a J :=
  ordinaryIso (P023LocalIntegration.localFace x d n hn (actualIntersectionOpen x d n hn S a hS J hJa))
    (selectedFace x d n hn S a J) (openToSelected x d n hn S a hS J hJa)
    (openToSelected_face x d n hn S a hS J hJa)

/-- The original preimage admissible open pair and the original P013
selected admissible pair are isomorphic on exactly the same filled points. -/
def admissibleOpenSelectedIso :
    P023LocalIntegration.originalPair x d n hn (actualIntersectionOpen x d n hn S a hS J hJa) ≅ selectedAdmissiblePair x d n hn S a J :=
  admissibleIso (P023LocalIntegration.localFace x d n hn (actualIntersectionOpen x d n hn S a hS J hJa))
    (selectedFace x d n hn S a J) (openToSelected x d n hn S a hS J hJa)
    (openToSelected_face x d n hn S a hS J hJa) x d n hn
    (P023LocalIntegration.openIntoCap x d n (actualIntersectionOpen x d n hn S a hS J hJa)) (DR03.localIntoCap x d n hn S a J).hom
    (openToSelected_intoCap x d n hn S a hS J hJa)

def ordinaryRelativeIso := relativeChainIso (ordinaryOpenSelectedIso x d n hn S a hS J hJa)
def admissibleRelativeIso := relativeChainIso (admissibleOpenSelectedIso x d n hn S a hS J hJa)
def ordinaryAbsoluteIso := absoluteChainIso (ordinaryOpenSelectedIso x d n hn S a hS J hJa)
def admissibleAbsoluteIso := absoluteChainIso (admissibleOpenSelectedIso x d n hn S a hS J hJa)

theorem inclusion_naturality :
    (admissibleOpenSelectedIso x d n hn S a hS J hJa).hom ≫
      selectedAdmissibleInclusion x d n hn S a J =
    P023LocalIntegration.originalAdmissibleInclusion x d n hn (actualIntersectionOpen x d n hn S a hS J hJa) ≫
      (ordinaryOpenSelectedIso x d n hn S a hS J hJa).hom :=
  admissibleIso_inclusion _ _ _ _ _ _ _ _ _ _ _

theorem inverse_inclusion_naturality :
    (admissibleOpenSelectedIso x d n hn S a hS J hJa).inv ≫
      P023LocalIntegration.originalAdmissibleInclusion x d n hn (actualIntersectionOpen x d n hn S a hS J hJa) =
    selectedAdmissibleInclusion x d n hn S a J ≫
      (ordinaryOpenSelectedIso x d n hn S a hS J hJa).inv :=
  admissibleIso_inverse_inclusion _ _ _ _ _ _ _ _ _ _ _

theorem ordinary_quotient_naturality :
    (ordinaryAbsoluteIso x d n hn S a hS J hJa).hom ≫
      (selectedOrdinaryPair x d n hn S a J).chainComplexπ rationalCoeff =
    (P023LocalIntegration.originalOrdinaryPair x d n hn (actualIntersectionOpen x d n hn S a hS J hJa)).chainComplexπ rationalCoeff ≫
      (ordinaryRelativeIso x d n hn S a hS J hJa).hom :=
  SSetPair.chainComplexπ_naturality rationalCoeff _

theorem admissible_quotient_naturality :
    (admissibleAbsoluteIso x d n hn S a hS J hJa).hom ≫
      (selectedAdmissiblePair x d n hn S a J).chainComplexπ rationalCoeff =
    (P023LocalIntegration.originalPair x d n hn (actualIntersectionOpen x d n hn S a hS J hJa)).chainComplexπ rationalCoeff ≫
      (admissibleRelativeIso x d n hn S a hS J hJa).hom :=
  SSetPair.chainComplexπ_naturality rationalCoeff _

theorem ordinary_inverse_quotient_naturality :
    (ordinaryAbsoluteIso x d n hn S a hS J hJa).inv ≫
      (P023LocalIntegration.originalOrdinaryPair x d n hn (actualIntersectionOpen x d n hn S a hS J hJa)).chainComplexπ rationalCoeff =
    (selectedOrdinaryPair x d n hn S a J).chainComplexπ rationalCoeff ≫
      (ordinaryRelativeIso x d n hn S a hS J hJa).inv :=
  SSetPair.chainComplexπ_naturality rationalCoeff _

theorem admissible_inverse_quotient_naturality :
    (admissibleAbsoluteIso x d n hn S a hS J hJa).inv ≫
      (P023LocalIntegration.originalPair x d n hn (actualIntersectionOpen x d n hn S a hS J hJa)).chainComplexπ rationalCoeff =
    (selectedAdmissiblePair x d n hn S a J).chainComplexπ rationalCoeff ≫
      (admissibleRelativeIso x d n hn S a hS J hJa).inv :=
  SSetPair.chainComplexπ_naturality rationalCoeff _

theorem comparison_naturality :
    (admissibleRelativeIso x d n hn S a hS J hJa).hom ≫
      selectedRelativeComparison x d n hn S a J =
    SSetPair.chainComplexMap (P023LocalIntegration.originalAdmissibleInclusion x d n hn (actualIntersectionOpen x d n hn S a hS J hJa)) rationalCoeff ≫
      (ordinaryRelativeIso x d n hn S a hS J hJa).hom := by
  change ((SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map _ ≫
      ((SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map _ =
    ((SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map _ ≫
      ((SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map _
  rw [← Functor.map_comp, inclusion_naturality, Functor.map_comp]

theorem inverse_comparison_naturality :
    (admissibleRelativeIso x d n hn S a hS J hJa).inv ≫
      SSetPair.chainComplexMap (P023LocalIntegration.originalAdmissibleInclusion x d n hn (actualIntersectionOpen x d n hn S a hS J hJa)) rationalCoeff =
    selectedRelativeComparison x d n hn S a J ≫
      (ordinaryRelativeIso x d n hn S a hS J hJa).inv := by
  change ((SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map _ ≫
      ((SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map _ =
    ((SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map _ ≫
      ((SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map _
  rw [← Functor.map_comp, inverse_inclusion_naturality, Functor.map_comp]


/-- The transport commutes with the original map to the filled cap. -/
theorem ordinary_intoCap :
    (ordinaryOpenSelectedIso x d n hn S a hS J hJa).hom ≫
      selectedIntoCapOrdinary x d n hn S a J =
    P023LocalIntegration.originalIntoCapOrdinary x d n hn
      (actualIntersectionOpen x d n hn S a hS J hJa) := by
  change TopPair.toSSetPair.map _ ≫ TopPair.toSSetPair.map _ = TopPair.toSSetPair.map _
  rw [← Functor.map_comp]
  congr 1

theorem admissible_intoCap :
    (admissibleOpenSelectedIso x d n hn S a hS J hJa).hom ≫
      selectedIntoCapAdmissible x d n hn S a J =
    P023LocalIntegration.originalIntoCap x d n hn
      (actualIntersectionOpen x d n hn S a hS J hJa) := by
  apply MorphismProperty.Arrow.Hom.ext
  · ext k s
    rfl
  · ext k s
    rfl

/-- The transferred comparison square also uses the original global SC20
comparison, with the actual local-to-filled maps on both paths. -/
theorem global_comparison_naturality :
    (admissibleRelativeIso x d n hn S a hS J hJa).hom ≫
      SSetPair.chainComplexMap (selectedIntoCapAdmissible x d n hn S a J) rationalCoeff ≫
      (SC20.actual.carrier x d n hn).relativeComparison =
    SSetPair.chainComplexMap
      (P023LocalIntegration.originalAdmissibleInclusion x d n hn
        (actualIntersectionOpen x d n hn S a hS J hJa)) rationalCoeff ≫
      (ordinaryRelativeIso x d n hn S a hS J hJa).hom ≫
      SSetPair.chainComplexMap (selectedIntoCapOrdinary x d n hn S a J) rationalCoeff := by
  rw [selectedComparison_naturality, ← Category.assoc, comparison_naturality, Category.assoc]

end Selected

section Restriction
open GC01 DR01 P023Selected
open SourceCapBranchedCarrier SourceActualCapInteriorModel
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (S : range (inclusion (actualBoundary x d n hn) true) → Set (ActualAuxiliaryDouble x d n hn))
    (a : Finset (range (inclusion (actualBoundary x d n hn) true))) (hS : ∀ p, IsOpen (S p))
    (J K : Set (range (inclusion (actualBoundary x d n hn) true)))
    (hJa : J ⊆ (↑a : Set (range (inclusion (actualBoundary x d n hn) true))))
    (hKa : K ⊆ (↑a : Set (range (inclusion (actualBoundary x d n hn) true))))
    (hJK : J ⊆ K)

include hJK in
theorem open_antitone :
    actualIntersectionOpen x d n hn S a hS K hKa ≤ actualIntersectionOpen x d n hn S a hS J hJa := by
  intro y hy
  change inclusion (actualBoundary x d n hn) true y ∈ ⋂ p ∈ J, S p
  exact mem_iInter₂.mpr (fun p hp => mem_iInter₂.mp hy p (hJK hp))

theorem ordinary_restriction_naturality :
    P023LocalIntegration.originalRestrictionOrdinary x d n hn
        (actualIntersectionOpen x d n hn S a hS J hJa)
        (actualIntersectionOpen x d n hn S a hS K hKa)
        (open_antitone x d n hn S a hS J K hJa hKa hJK) ≫
      (ordinaryOpenSelectedIso x d n hn S a hS J hJa).hom =
    (ordinaryOpenSelectedIso x d n hn S a hS K hKa).hom ≫
      selectedRestrictionOrdinary x d n hn S a hJK := by
  change TopPair.toSSetPair.map _ ≫ TopPair.toSSetPair.map _ =
    TopPair.toSSetPair.map _ ≫ TopPair.toSSetPair.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1

theorem admissible_restriction_naturality :
    P023LocalIntegration.originalRestriction x d n hn
        (actualIntersectionOpen x d n hn S a hS J hJa)
        (actualIntersectionOpen x d n hn S a hS K hKa)
        (open_antitone x d n hn S a hS J K hJa hKa hJK) ≫
      (admissibleOpenSelectedIso x d n hn S a hS J hJa).hom =
    (admissibleOpenSelectedIso x d n hn S a hS K hKa).hom ≫
      selectedRestrictionAdmissible x d n hn S a hJK := by
  apply MorphismProperty.Arrow.Hom.ext
  · ext k s
    rfl
  · ext k s
    rfl

end Restriction

#print axioms ordinaryOpenSelectedIso
#print axioms admissibleOpenSelectedIso
#print axioms admissible_quotient_naturality
#print axioms comparison_naturality
#print axioms inverse_comparison_naturality
#print axioms ordinary_intoCap
#print axioms admissible_intoCap
#print axioms global_comparison_naturality
#print axioms ordinary_restriction_naturality
#print axioms admissible_restriction_naturality
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P023PairTransport
