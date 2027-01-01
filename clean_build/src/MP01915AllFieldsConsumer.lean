import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.MP01
import SC33CandidateConsumer
import MP01AdmissionSubsequentUse
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open CategoryTheory AlgebraicTopology
open scoped BigOperators TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP01915
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapIntrinsicCollar
open MP02
open CurrentCoefficients SC20Actual MP01Physical MP01Port MP01Port.SheetSum
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : ℕ)
local notation "N" => p+1
local notation "H" => currentH2CObject (CapFilledCarrier x d N)
/-- Reads the complete first original expansion, not only the eigen sector. -/
theorem coordinate_expansion (z : H) :
    (∑ j : Fin N, ∑ i : Fin 2, (actualComplexAdjacentCoordinates x d p z).val j i •
      currentFilledComplexMembrane x d N (Nat.zero_lt_succ p) j i) = z :=
  (MP01.actual.originalPhysicalCoordinates x d N (Nat.zero_lt_succ p)).1 z
/-- Reads the second expansion for every eta, not just primitive roots. -/
theorem eigen_expansion (eta : ℂ) (v : CapVector) :
    actualCapEigenClass x d p eta v =
      ∑ j : Fin N, ∑ i : Fin 2, ((eta⁻¹ ^ j.val - 1)*v i) •
        currentFilledComplexMembrane x d N (Nat.zero_lt_succ p) j i :=
  (MP01.actual.originalPhysicalCoordinates x d N (Nat.zero_lt_succ p)).2 eta v

theorem prefix_readback : MP01.physicalPrefix x d p :=
  MP01.actual.originalSheetPrefix x d p

theorem coefficient_readback : MP01.sameCapCoefficient x d N :=
  MP01.actual.originalCapCoefficient x d N (Nat.zero_lt_succ p)
/-- No spurious n>=2 restriction is added to the canonical row. -/
theorem degree_one : MP01.physicalBinding x d 1 (by decide) ∧
    MP01.sameCapCoefficient x d 1 :=
  ⟨MP01.actual.originalPhysicalCoordinates x d 1 (by decide),
   MP01.actual.originalCapCoefficient x d 1 (by decide)⟩
/-- An arbitrary actual linear operator consumes the canonical first expansion. -/
theorem mapped_expansion (A : H →ₗ[ℂ] H) (z : H) :
    A z = ∑ j : Fin N, ∑ i : Fin 2,
      (actualComplexAdjacentCoordinates x d p z).val j i •
      A (currentFilledComplexMembrane x d N (Nat.zero_lt_succ p) j i) := by
  have h := congrArg A (coordinate_expansion x d p z)
  simpa only [map_sum, map_smul] using h.symm
/-- Literal finitecap projector, not a renamed abstract stand-in. -/
theorem physical_projector_expansion (eta : ℂ) (z : H) :
    physicalFourierAverage x d p eta z = ∑ j : Fin N, ∑ i : Fin 2,
      (actualComplexAdjacentCoordinates x d p z).val j i •
      physicalFourierAverage x d p eta
        (currentFilledComplexMembrane x d N (Nat.zero_lt_succ p) j i) :=
  mapped_expansion x d p (physicalFourierAverage x d p eta) z

#print axioms coordinate_expansion
#print axioms eigen_expansion
#print axioms coefficient_readback
#print axioms physical_projector_expansion
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP01915
