import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24LocalNeighborhoods
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint EndpointIndexContracts
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261114.ActualSmoothScalarPeriod075
open GG20 GG22 GG21ConjugationFunctor
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (hPositive : PositiveNormalConvention S)
  (anchor : Circle) (D20 : GG20Data x d S anchor)
include hS hPositive anchor D20

/-- An actual neighborhood germ, not a conditional local-path formula.
Local connectedness is constructed from the literal cap pullback covering. -/
theorem actualChosenCoverModelFrame_germ (a : ActualBoundaryCover x d n) :
    actualChosenCoverModelFrame x d S hAb =ᶠ[𝓝 a]
      (fun b=>actualChosenCoverModelFrame x d S hAb a *
        cartanAdjointHom (Circle.exp
          ((actualSmoothScalarPhaseFamily S hAb true (actualBoundaryCoverProjection x d n a)).phase
            (actualBoundaryCoverProjection x d n b)))) := by
  letI := actualBoundaryCover_locallyPathConnected x d n
  let P := actualSmoothScalarPhaseFamily S hAb true (actualBoundaryCoverProjection x d n a)
  let U := (actualBoundaryCoverProjection x d n) ⁻¹' P.domain
  have ho : IsOpen U := P.domain_isOpen.preimage (actualBoundaryCoverProjection x d n).continuous
  have ha : a∈U := P.center_mem
  have hn : pathComponentIn U a ∈ 𝓝 a := pathComponentIn_mem_nhds (ho.mem_nhds ha)
  filter_upwards [hn] with b hb
  obtain ⟨p,hp⟩ := hb
  have h := actualChosenCoverModelFrame_local x d S hS hAb hPositive anchor D20 p
    (actualBoundaryCoverProjection x d n a) hp
  have hz := P.phase_zero
  change P.phase (actualBoundaryCoverProjection x d n a)=0 at hz
  change actualChosenCoverModelFrame x d S hAb b =
    actualChosenCoverModelFrame x d S hAb a *
      cartanAdjointHom (Circle.exp (P.phase (actualBoundaryCoverProjection x d n b)))
  change actualChosenCoverModelFrame x d S hAb b =
    actualChosenCoverModelFrame x d S hAb a *
      cartanAdjointHom (Circle.exp (P.phase (actualBoundaryCoverProjection x d n b)-
        P.phase (actualBoundaryCoverProjection x d n a))) at h
  rw [hz,sub_zero] at h
  exact h
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24.actualChosenCoverModelFrame_germ
