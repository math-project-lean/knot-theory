import SC25SupportExcision

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set CategoryTheory
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open SC20Actual AD02Reentry1015 AD03Reentry1023
open P009Applications P009Relative P022SelectedSupport

variable {Y : Type} [TopologicalSpace Y]
variable {K L : (Singular (Y:=Y)).Subcomplex}

def supportedComparison (h : K ≤ L) (O : Set Y) :
    supportedPair K O ⟶ supportedPair L O :=
  SSetPair.homMk (SSet.Subcomplex.homOfLE (supportLE h O))
    (SSet.Subcomplex.homOfLE h) (by ext q s; rfl)

def interSupportedComparison (h : K ≤ L) (U O : Set Y) :
    (supported K U).interPair (supported K O) ⟶
      (supported L U).interPair (supported L O) :=
  SSetPair.homMk
    (SSet.Subcomplex.homOfLE (inf_le_inf (supportLE h U) (supportLE h O)))
    (SSet.Subcomplex.homOfLE (supportLE h U)) (by ext q s; rfl)

theorem support_inter_eq (K : (Singular (Y:=Y)).Subcomplex) (U O : Set Y) :
    supported K U ⊓ supported K O = supported (supported K O) U := by
  ext q s
  constructor
  · intro hs
    exact ⟨⟨hs.1.1,hs.2.2⟩,hs.1.2⟩
  · intro hs
    exact ⟨⟨hs.1.1,hs.2⟩,hs.1⟩

theorem interSupportedComparison_quasiIso
    (K : (Singular (Y:=Y)).Subcomplex) (U O : Set Y)
    (habs : QuasiIso (SSet.chainComplexMap
      (K.preimage (subsetSingularInclusion U)).ι rationalCoeff))
    (hboundary : QuasiIso (SSet.chainComplexMap
      (K.preimage (boundaryInclusion O U)).ι rationalCoeff)) :
    QuasiIso (SSetPair.chainComplexMap
      (interSupportedComparison (show K ≤ ⊤ from le_top) U O) rationalCoeff) := by
  apply P022Global.relativeComparison_of_absolute_boundary
  · apply P022SelectedOrdered.quasiIso_homOfLE_congr
      (inf_le_inf (supportLE (show K ≤ ⊤ from le_top) U) (supportLE (show K ≤ ⊤ from le_top) O))
      (supportLE (supportLE (K:=K) le_top O) U)
    · exact support_inter_eq K U O
    · exact support_inter_eq ⊤ U O
    · exact supported_boundary_quasiIso K O U hboundary
  · exact supported_quasiIso K U habs

theorem supportExcision_natural (h : K ≤ L) (U O : Set Y) :
    interSupportedComparison h U O ≫ supportExcisionMap L U O =
      supportExcisionMap K U O ≫ supportedComparison h O := by
  apply MorphismProperty.Arrow.Hom.ext <;> ext q s <;> rfl

theorem supportedComparison_of_local
    (K : (Singular (Y:=Y)).Subcomplex) (hK : AffineClosed K)
    (U O : Set Y) (hU : IsOpen U) (hO : IsOpen O) (hcov : U ∪ O = univ)
    (habs : QuasiIso (SSet.chainComplexMap
      (K.preimage (subsetSingularInclusion U)).ι rationalCoeff))
    (hboundary : QuasiIso (SSet.chainComplexMap
      (K.preimage (boundaryInclusion O U)).ι rationalCoeff)) :
    QuasiIso (SSetPair.chainComplexMap
      (supportedComparison (show K ≤ ⊤ from le_top) O) rationalCoeff) := by
  let F := (SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff
  letI := supportExcisionMap_quasiIso K hK U O hU hO hcov
  letI := supportExcisionMap_quasiIso ⊤ ordinary_affine_closed U O hU hO hcov
  letI := interSupportedComparison_quasiIso K U O habs hboundary
  apply (quasiIso_iff_comp_left (F.map (supportExcisionMap K U O))
    (F.map (supportedComparison (show K ≤ ⊤ from le_top) O))).mp
  rw [← F.map_comp, ← supportExcision_natural, F.map_comp]
  infer_instance

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
