import SC25SupportTwoCover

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
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05T1059
open P009Applications P009Relative

variable {Y : Type} [TopologicalSpace Y]

abbrev supportedPair (K : (Singular (Y:=Y)).Subcomplex) (O : Set Y) : SSetPair :=
  fullPair (show supported K O ≤ K from inf_le_left)

def twoSupportToFull (K : (Singular (Y:=Y)).Subcomplex) (U O : Set Y) :
    subcomplexSupPair (supported K U) (supported K O) ⟶ supportedPair K O :=
  SSetPair.homMk (𝟙 _) (SSet.Subcomplex.homOfLE
    (show supported K U ⊔ supported K O ≤ K from sup_le inf_le_left inf_le_left))
    (by ext q s; rfl)

theorem twoSupportToFull_quasiIso (K : (Singular (Y:=Y)).Subcomplex)
    (hK : AffineClosed K) (U O : Set Y) (hU : IsOpen U) (hO : IsOpen O)
    (hcov : U ∪ O = univ) :
    QuasiIso (SSetPair.chainComplexMap (twoSupportToFull K U O) rationalCoeff) := by
  apply P022Global.relativeComparison_of_absolute_boundary
  · change QuasiIso (((SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map (𝟙 _))
    rw [CategoryTheory.Functor.map_id]
    infer_instance
  · exact twoSupport_quasiIso K hK U O hU hO hcov

def supportExcisionMap (K : (Singular (Y:=Y)).Subcomplex) (U O : Set Y) :
    (supported K U).interPair (supported K O) ⟶ supportedPair K O :=
  subcomplexSupExcision (supported K U) (supported K O) ≫ twoSupportToFull K U O

theorem supportExcisionMap_quasiIso (K : (Singular (Y:=Y)).Subcomplex)
    (hK : AffineClosed K) (U O : Set Y) (hU : IsOpen U) (hO : IsOpen O)
    (hcov : U ∪ O = univ) :
    QuasiIso (SSetPair.chainComplexMap (supportExcisionMap K U O) rationalCoeff) := by
  letI := subcomplexSupExcision_isIso (supported K U) (supported K O)
  letI := twoSupportToFull_quasiIso K hK U O hU hO hcov
  change QuasiIso (((SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map
    (subcomplexSupExcision (supported K U) (supported K O) ≫ twoSupportToFull K U O))
  rw [CategoryTheory.Functor.map_comp]
  infer_instance

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
