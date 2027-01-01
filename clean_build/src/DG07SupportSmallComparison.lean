import SC25SupportTwoCover

/-! The actual two-open-set small-chain comparison on an arbitrary
singular support complement. A simplex in the union is never assumed to
lie in either one of its two members. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set CategoryTheory
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG07
open SC20Actual AD02Reentry1015 AD03Reentry1023
open P009Applications P009Relative P022SelectedSupport

variable {Y : Type} [TopologicalSpace Y]

def unionSmallSpecies (U V : Set Y) : (Singular (Y:=Y)).Subcomplex :=
  supported (⊤ : (Singular (Y:=Y)).Subcomplex) U ⊔ supported ⊤ V

theorem unionSmallSpecies_le (U V : Set Y) :
    unionSmallSpecies U V ≤ supported (⊤ : (Singular (Y:=Y)).Subcomplex) (U ∪ V) := by
  intro q s hs
  rcases hs with hs | hs
  · exact ⟨trivial,fun z => Or.inl (hs.2 z)⟩
  · exact ⟨trivial,fun z => Or.inr (hs.2 z)⟩

theorem unionSmallSpecies_preimage (U V : Set Y) :
    (unionSmallSpecies U V).preimage (subsetSingularInclusion (U ∪ V)) =
      supported (⊤ : (Singular (Y:=↥(U ∪ V))).Subcomplex) (Subtype.val ⁻¹' U) ⊔
        supported ⊤ (Subtype.val ⁻¹' V) := by
  ext q s
  rfl

theorem unionSmallSpecies_supported (U V : Set Y) :
    supported (unionSmallSpecies U V) (U ∪ V) = unionSmallSpecies U V := by
  ext q s
  constructor
  · exact fun h => h.1
  · intro h
    exact ⟨h,(unionSmallSpecies_le U V q h).2⟩

theorem unionSmallSpecies_quasiIso (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V) :
    QuasiIso (SSet.chainComplexMap
      (SSet.Subcomplex.homOfLE (unionSmallSpecies_le U V)) rationalCoeff) := by
  have hp : QuasiIso (SSet.chainComplexMap
      ((unionSmallSpecies U V).preimage (subsetSingularInclusion (U ∪ V))).ι
        rationalCoeff) := by
    rw [unionSmallSpecies_preimage]
    let A : Set ↥(U ∪ V) := Subtype.val ⁻¹' U
    let B : Set ↥(U ∪ V) := Subtype.val ⁻¹' V
    have hc : A ∪ B = univ := by
      apply Set.eq_univ_of_forall
      intro y
      exact y.property
    letI := SC25.twoSupport_quasiIso (⊤ : (Singular (Y:=↥(U ∪ V))).Subcomplex)
      ordinary_affine_closed A B (hU.preimage continuous_subtype_val)
        (hV.preimage continuous_subtype_val) hc
    let F := (SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff
    have he : (supported (⊤ : (Singular (Y:=↥(U ∪ V))).Subcomplex) A ⊔
        supported ⊤ B).ι = SSet.Subcomplex.homOfLE
        (show supported (⊤ : (Singular (Y:=↥(U ∪ V))).Subcomplex) A ⊔
          supported ⊤ B ≤ ⊤ from le_top) ≫
            (SSet.Subcomplex.topIso (Singular (Y:=↥(U ∪ V)))).hom := rfl
    rw [he]
    change QuasiIso (F.map (_ ≫ _))
    rw [F.map_comp]
    infer_instance
  have h := supported_quasiIso (unionSmallSpecies U V) (U ∪ V) hp
  apply P022SelectedOrdered.quasiIso_homOfLE_congr _
    (supportLE (K:=unionSmallSpecies U V) le_top (U ∪ V))
  · exact (unionSmallSpecies_supported U V).symm
  · rfl
  · exact h

abbrev unionSmallPair (U V : Set Y) : SSetPair :=
  SSetPair.of (unionSmallSpecies U V).ι

abbrev unionSupportedPair (U V : Set Y) : SSetPair :=
  SSetPair.of (supported (⊤ : (Singular (Y:=Y)).Subcomplex) (U ∪ V)).ι

def unionSmallToSupported (U V : Set Y) : unionSmallPair U V ⟶ unionSupportedPair U V :=
  SSetPair.homMk (SSet.Subcomplex.homOfLE (unionSmallSpecies_le U V)) (𝟙 _)
    (by ext q s; rfl)

theorem unionSmallToSupported_quasiIso (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V) :
    QuasiIso (SSetPair.chainComplexMap (unionSmallToSupported U V) rationalCoeff) := by
  apply P022Global.relativeComparison_of_absolute_boundary
  · exact unionSmallSpecies_quasiIso U V hU hV
  · change QuasiIso (((SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map (𝟙 _))
    rw [CategoryTheory.Functor.map_id]
    infer_instance

def ordinaryUnionSupportIso (U V : Set Y) :
    TopPair.toSSetPair.obj (TopPair.ofSubset (X:=TopCat.of Y) (U ∪ V)) ≅
      unionSupportedPair U V :=
  MorphismProperty.Arrow.isoMk (ordinarySupportIso (U ∪ V)) (Iso.refl _)
    (by ext q s; rfl)

def unionSmallToOrdinary (U V : Set Y) : unionSmallPair U V ⟶
    TopPair.toSSetPair.obj (TopPair.ofSubset (X:=TopCat.of Y) (U ∪ V)) :=
  unionSmallToSupported U V ≫ (ordinaryUnionSupportIso U V).inv

theorem unionSmallToOrdinary_quasiIso (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V) :
    QuasiIso (SSetPair.chainComplexMap (unionSmallToOrdinary U V) rationalCoeff) := by
  let F := (SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff
  letI := unionSmallToSupported_quasiIso U V hU hV
  change QuasiIso (F.map (_ ≫ _))
  rw [F.map_comp]
  infer_instance

theorem unionSmallToOrdinary_right (U V : Set Y) :
    (unionSmallToOrdinary U V).right = 𝟙 _ := rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG07
