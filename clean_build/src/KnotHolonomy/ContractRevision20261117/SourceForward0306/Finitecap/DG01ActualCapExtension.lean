import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01OriginalCapRestrictionIso
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01RelativeH2Naturality
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

def originalRelativeH2Iso : doubleRelativeH2 x d n hn ≅ capRelativeH2 x d n hn := by
  let : IsIso (restrictionRelativeH2 x d n hn) := originalCapRestrictionIso x d n hn 2
  exact asIso (restrictionRelativeH2 x d n hn)

def capExtensionH2 : capRelativeH2 x d n hn ⟶ doubleH2 x d n hn :=
  (originalRelativeH2Iso x d n hn).inv ≫ forgetDoubleH2 x d n hn

theorem capExtensionH2_restrict :
    capExtensionH2 x d n hn ≫ restrictionH2 x d n hn = forgetCapH2 x d n hn := by
  rw [capExtensionH2, Category.assoc, ← relative_H2_forgetting_square]
  change (originalRelativeH2Iso x d n hn).inv ≫ (originalRelativeH2Iso x d n hn).hom ≫ _ = _
  simp

theorem capExtensionH2_forget :
    restrictionRelativeH2 x d n hn ≫ capExtensionH2 x d n hn = forgetDoubleH2 x d n hn := by
  change (originalRelativeH2Iso x d n hn).hom ≫ (originalRelativeH2Iso x d n hn).inv ≫ _ = _
  simp
#print axioms originalRelativeH2Iso
#print axioms capExtensionH2_restrict
#print axioms capExtensionH2_forget
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
