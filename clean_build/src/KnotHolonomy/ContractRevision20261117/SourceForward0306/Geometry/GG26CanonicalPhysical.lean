import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26CanonicalRoot
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26CanonicalFibre
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry EndpointIndexContracts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open GG16 GG17 GG26 GG21Production GG21ActualRootReadout GG21PositiveAxisPoint GG21WithinPacket
open GG21WithinGlobalReturn GG21WithinEndpoint GG21GlobalEndTransport
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)

def frameConjugation : (AdjointModel ≃ₗᵢ[ℝ] AdjointModel) →*
    (V S hS hAb anchor ≃ₗᵢ[ℝ] V S hS hAb anchor) where
  toFun L := ((initialFrame S hS hAb anchor).symm.trans L).trans (initialFrame S hS hAb anchor)
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro v
    exact (initialFrame S hS hAb anchor).apply_symm_apply v
  map_mul' L M := by
    apply LinearIsometryEquiv.ext
    intro v
    change initialFrame S hS hAb anchor (L (M ((initialFrame S hS hAb anchor).symm v))) =
      initialFrame S hS hAb anchor (L ((initialFrame S hS hAb anchor).symm
        (initialFrame S hS hAb anchor (M ((initialFrame S hS hAb anchor).symm v)))))
    rw [LinearIsometryEquiv.symm_apply_apply]

theorem rho_generator_pow : (rho S hS hAb anchor 1)^nu=1 := by
  change (frameConjugation S hS hAb anchor
    (originalFiniteIsometry S.bundle (S.atlas.charts (positiveAxisSurface (d:=d) anchor)) 1))^nu=1
  rw [←map_pow,originalFiniteIsometry_generator_pow_order,map_one]

/-- Literal original physical loop transport on the same original initial
fibre, with the actual chosen physical positive loop as input. -/
def originalPositiveOperator : V S hS hAb anchor ≃ₗᵢ[ℝ] V S hS hAb anchor :=
  originalEndLoopTransportHom S hAb true
    (originalAnchor S hS hAb anchor (GG21Production.radius S anchor) (GG21Production.radius_pos S anchor))
    (initialPoint S hS hAb anchor)
    (withinPacket_domain S hS hAb anchor (GG21Production.radius S anchor) (GG21Production.radius_pos S anchor) 0).1
    (FundamentalGroup.fromPath ⟦originalPositiveLoop S hS hAb anchor
      (GG21Production.radius S anchor) (GG21Production.radius_pos S anchor)⟧)

theorem physicalPositiveReturn_original (v : V S hS hAb anchor) :
    physicalPositiveReturn S hS hAb anchor v=originalPositiveOperator S hS hAb anchor v := by
  have h := actualNormalizedLoopOperator_positive S hS hAb anchor
    (GG21Production.radius S anchor) (GG21Production.radius_pos S anchor)
    ((initialFrame S hS hAb anchor).symm v)
  change (initialFrame S hS hAb anchor).symm
    (originalPositiveOperator S hS hAb anchor
      (initialFrame S hS hAb anchor ((initialFrame S hS hAb anchor).symm v))) = _ at h
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  rw [physicalPositiveReturn,←h,LinearIsometryEquiv.apply_symm_apply]

theorem originalPositiveOperator_inverse :
    originalPositiveOperator S hS hAb anchor=(rho S hS hAb anchor 1).symm := by
  apply LinearIsometryEquiv.ext
  intro v
  rw [←physicalPositiveReturn_original,physicalPositiveReturn_eq_inverse]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26CanonicalFibre
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26CanonicalFibre.rho_generator_pow
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26CanonicalFibre.physicalPositiveReturn_original
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26CanonicalFibre.originalPositiveOperator_inverse
