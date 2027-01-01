import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24PathIndependence
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24LocalPhaseIncrement
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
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
include hS hPositive anchor D20

theorem actualChosenCoverModelFrame_along {a b : ActualBoundaryCover x d n} (p : Path a b) :
    actualChosenCoverModelFrame x d S hAb b =
      actualChosenCoverModelFrame x d S hAb a * actualCoverPathAction x d S hAb p := by
  have h := actualChosenCoverModelFrame_readback x d S hS hAb hPositive anchor D20
    (GG22Data.ofOriginal x d) b ((actualBoundaryBasedPath x d n a).trans p)
  rw [actualCoverPathAction_trans] at h
  exact h

/-- Local formula on any actual projected path contained in the selected
phase patch. Neither local constant transition nor parallel frame is assumed. -/
theorem actualChosenCoverModelFrame_local {a b : ActualBoundaryCover x d n}
    (p : Path a b) (c : Complement d.representative)
    (hp : ∀t, actualBoundaryCoverProjection x d n (p t) ∈
      (actualSmoothScalarPhaseFamily S hAb true c).domain) :
    actualChosenCoverModelFrame x d S hAb b =
      actualChosenCoverModelFrame x d S hAb a *
      cartanAdjointHom (Circle.exp ((actualSmoothScalarPhaseFamily S hAb true c).phase
        (actualBoundaryCoverProjection x d n b) -
        (actualSmoothScalarPhaseFamily S hAb true c).phase (actualBoundaryCoverProjection x d n a))) := by
  rw [actualChosenCoverModelFrame_along x d S hS hAb hPositive anchor D20 p]
  congr 1
  exact actualBoundaryPathAction_local x d S hAb
    (p.map (actualBoundaryCoverProjection x d n).continuous) c hp
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24.actualChosenCoverModelFrame_local
