import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24Data
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint EndpointIndexContracts
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261114.ActualSmoothScalarPeriod075
open KnotHolonomy.Family KnotComplement
open GG20 GG22 GG21ConjugationFunctor
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (hPositive : PositiveNormalConvention S)
  (anchor : Circle) (D20 : GG20Data x d S anchor)
open GG24

theorem actualCoverPathAction_positiveDeck {a b : ActualBoundaryCover x d n} (p : Path a b) :
    actualCoverPathAction x d S hAb (p.map (actualBoundaryPositiveDeck x d n).continuous)=
      actualCoverPathAction x d S hAb p := by
  have he : (p.map (actualBoundaryPositiveDeck x d n).continuous).map
      (actualBoundaryCoverProjection x d n).continuous=
      p.map (actualBoundaryCoverProjection x d n).continuous := by
    apply Path.ext
    funext t
    rfl
  unfold actualCoverPathAction
  rw [he]

/-- The literal positive cap deck's coefficient, read from the actual global
path frame. Identification with the original rho generator remains separate. -/
def actualPositiveDeckModelCoefficient : AdjointModel ≃ₗᵢ[ℝ] AdjointModel :=
  actualChosenCoverModelFrame x d S hAb
    (actualBoundaryPositiveDeck x d n (actualBoundaryCoverBasepoint x d n))

include hS hPositive anchor D20 in
theorem actualChosenCoverModelFrame_positiveDeck (a : ActualBoundaryCover x d n) :
    actualChosenCoverModelFrame x d S hAb (actualBoundaryPositiveDeck x d n a)=
      actualPositiveDeckModelCoefficient x d S hAb * actualChosenCoverModelFrame x d S hAb a := by
  have h := actualChosenCoverModelFrame_along x d S hS hAb hPositive anchor D20
    ((actualBoundaryBasedPath x d n a).map (actualBoundaryPositiveDeck x d n).continuous)
  rw [actualCoverPathAction_positiveDeck] at h
  exact h
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.actualChosenCoverModelFrame_positiveDeck
