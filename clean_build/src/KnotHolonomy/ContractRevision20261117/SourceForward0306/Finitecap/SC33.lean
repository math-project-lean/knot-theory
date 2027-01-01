import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.MP02
import MP02918CanonicalSC33Consumer
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open scoped BigOperators TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier
open CurrentCoefficients MP01Physical MP01Port MP01Port.SheetSum MP02
namespace SC33
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : ℕ)
local notation "N" => p+1
local notation "H" => currentH2CObject (CapFilledCarrier x d N)
def originalMembraneFormula : Prop :=
  ∀ (eta : ℂ) (v : CapVector), actualCapEigenClass x d p eta v =
    ∑ j : Fin N, ∑ i : Fin 2, ((eta⁻¹^j.val-1)*v i) •
      currentFilledComplexMembrane x d N (Nat.zero_lt_succ p) j i
def originalPreimageFormula : Prop :=
  ∀ (eta : ℂ) (z : H) (i : Fin 2), actualEigenPreimage x d p eta z i =
    (N:ℂ)⁻¹ * ∑ j : Fin p,
      (actualComplexAdjacentCoordinates x d p z).val j.succ i * eta^(j.val+1)
def originalSectorAndOnto : Prop :=
  ∀ (eta : ℂ), eta^N=1 → eta≠1 →
    (∀ v, positiveDeckHom x d p (actualCapEigenClass x d p eta v) =
      eta • actualCapEigenClass x d p eta v) ∧
    (∀ z : H, actualCapEigenClass x d p eta (actualEigenPreimage x d p eta z) =
      physicalFourierAverage x d p eta z) ∧
    (∀ z : H, positiveDeckHom x d p z = eta • z →
      actualCapEigenClass x d p eta (actualEigenPreimage x d p eta z) = z)
end SC33
/-- C0306-241: the literal original membrane map, its actual Fourier preimage,
and exact onto statement for the positive geometric deck eigenspace. -/
structure SC33Data : Prop where
  originalMembranes : ∀ x d p, SC33.originalMembraneFormula x d p
  originalPreimages : ∀ x d p, SC33.originalPreimageFormula x d p
  originalOnto : ∀ x d p, SC33.originalSectorAndOnto x d p
namespace SC33
theorem actual : SC33Data := by
  constructor
  · intro x d p
    exact MP01915.eigen_expansion x d p
  · intro x d p
    exact actual_eigen_preimage_formula x d p
  · intro x d p eta root hne
    have hp : 0<p := by
      by_contra h
      have e : p=0 := by omega
      subst p
      simp only [Nat.zero_add, pow_one] at root
      exact hne root
    exact ⟨actual_all_root_eigen x d p eta root,
      MP02918.actual_projector_onto x d p hp eta root,
      MP02918.actual_eigenspace_onto x d p hp eta root⟩
#print axioms actual
end SC33
end KnotHolonomy.ContractRevision20261117.SourceForward0306
