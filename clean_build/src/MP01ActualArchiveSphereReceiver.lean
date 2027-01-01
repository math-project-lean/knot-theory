import SC30ArchiveSphereUniqueReadback
import MP01OriginalWeightedReceiver
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open CategoryTheory
open scoped TensorProduct BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP01Port
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier CurrentCoefficients SC20Actual DG08 DG08.NativeCut MP01Physical SheetSum
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : ℕ)
local notation "F" => CapFilledCarrier x d (p+1)
local notation "K" => LinearMap.ker (physicalSheetTotal x d p (Fin 2 → ℚ))
local notation "N" => p+1
local notation "hn" => Nat.zero_lt_succ p
local notation "B" => nativeAdjacentBasis x d p
local notation "H" => currentH2CObject F
local notation "T" => physicalTensorBalanced x d p

open SourceActualCapSlitContraction SourceActualCapCyclicCover SourceActualCapCyclicFibers
open SourceActualCapIntrinsicCollar
abbrev archivedSlitFiber := capCyclicCoverProjection x d N ⁻¹' {sourceCapSlitInclusion x d (sourceCapSlitOrigin x d)}
def archivedResidue : archivedSlitFiber x d p ≃ ZMod N :=
  (capCyclicFiberEquiv x d N _).symm.trans Multiplicative.toAdd
def archivedFinSheetEquiv : Fin N ≃ archivedSlitFiber x d p :=
  (@ZMod.finEquiv N ⟨(Nat.zero_lt_succ p).ne'⟩).toEquiv.trans (archivedResidue x d p).symm
theorem archivedFinSheetEquiv_is_current :
    archivedFinSheetEquiv x d p = currentNumberedRadialSheet x d N hn := rfl
def archiveComplexSphereValue (w : ℝ) (hw : 0<w) (h : w<capCollarWidth x d) (j : Fin N) (i : Fin 2) : H :=
  (filledH2CoefficientExtension x d N).hom
    ((1:ℂ) ⊗ₜ[ℚ] archiveSphereFilledValue x d p w hw h j i)
theorem archiveComplexSphereValue_actual (w : ℝ) (hw : 0<w) (h : w<capCollarWidth x d) (j : Fin N) (i : Fin 2) :
    archiveComplexSphereValue x d p w hw h j i = actualAdjacentMembrane x d p j i := by
  unfold archiveComplexSphereValue
  rw [archiveSphereFilledValue_eq]
  rfl
theorem originalWeightedArchiveSphereReceiver (w : ℝ) (hw : 0<w) (h : w<capCollarWidth x d)
    (eta : ℂ) (v : CapVector) :
    (∑ j : Fin N, ∑ i : Fin 2, ((eta⁻¹ ^ j.val - 1) * v i) •
      archiveComplexSphereValue x d p w hw h j i) = actualCapEigenClass x d p eta v := by
  simp_rw [archiveComplexSphereValue_actual]
  exact (actualCapEigenClass_physical_expansion x d p eta v).symm
#print axioms archivedFinSheetEquiv_is_current
#print axioms archiveComplexSphereValue_actual
#print axioms originalWeightedArchiveSphereReceiver
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP01Port
