import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWindingRootFinite
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26FullOrder
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ActualRootReadout
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry EndpointIndexContracts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open GG16 GG17 GG21LocalRootMonodromy GG21WithinGlobalReturn GG21PositiveAxisPoint
open GG21WithinPacket GG21WithinEndpoint GG21WithinNormalizedReturn GG21OutgoingPositivePacket
open GG21GlobalEndTransport GG17PhysicalEndpoint

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (hAb : AbelianBoundary S)
  (anchor : Circle) (ε : ℝ) (hε : 0<ε)

open GG21 GG18 GG19 GG20




def forgetIsometry : (AdjointModel ≃ₗᵢ[ℝ] AdjointModel) →*
    (AdjointModel ≃ₗ[ℝ] AdjointModel) where
  toFun T := T.toLinearEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

theorem actualNormalizedGenerator_full_inverse
    (D19 : GG19Data (ASDGeometry.endKnot (K:=K) true) anchor)
    (hlink : actualLoopLinking _ anchor D19 (originalPositiveLoop S hS hAb anchor ε hε)=1) :
    actualNormalizedGenerator S hS hAb anchor ε hε =
      forgetIsometry (GG26.originalFiniteIsometry S.bundle
        (S.atlas.charts (positiveAxisSurface (d:=d) anchor)) 1).symm := by
  have hf := actualNormalizedLoop_factor S hS hAb anchor ε hε D19
    (originalPositiveLoop S hS hAb anchor ε hε)
  rw [hlink,zpow_one] at hf
  rw [← hf]
  apply LinearEquiv.ext
  intro v
  rw [actualNormalizedLoopOperator_positive,normalizedGlobalPositiveReturn_eq_inverse]
  change ((S.atlas.charts (positiveAxisSurface (d:=d) anchor)).isotropy 1).symm v =
    (GG26.originalFiniteIsometry S.bundle (S.atlas.charts (positiveAxisSurface (d:=d) anchor)) 1).symm v
  rw [GG26.originalFiniteIsometry_generator]

theorem actualNormalizedGenerator_pow_order
    (D19 : GG19Data (ASDGeometry.endKnot (K:=K) true) anchor)
    (hlink : actualLoopLinking _ anchor D19 (originalPositiveLoop S hS hAb anchor ε hε)=1) :
    (actualNormalizedGenerator S hS hAb anchor ε hε)^nu=1 := by
  rw [actualNormalizedGenerator_full_inverse S hS hAb anchor ε hε D19 hlink,← map_pow]
  rw [GG26.originalFiniteIsometry_inverse_generator_pow_order,map_one]

/-- Whole actual physical loop operator, not merely its lower coefficient. -/
theorem actualNormalizedLoopOperator_link_mod_zero
    (D19 : GG19Data (ASDGeometry.endKnot (K:=K) true) anchor)
    (hlink : actualLoopLinking _ anchor D19 (originalPositiveLoop S hS hAb anchor ε hε)=1)
    (p : Path (endBoundary S.completion true (originalAnchor S hS hAb anchor ε hε)
      ((withinPacket S hS hAb anchor ε hε).physicalPath 0))
      (endBoundary S.completion true (originalAnchor S hS hAb anchor ε hε)
      ((withinPacket S hS hAb anchor ε hε).physicalPath 0)))
    (hz : (actualLoopLinking _ anchor D19 p : ZMod nu)=0) :
    actualNormalizedLoopOperator S hS hAb anchor ε hε p=1 := by
  have hd : (nu:ℤ) ∣ actualLoopLinking _ anchor D19 p :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  obtain ⟨k,hk⟩ := hd
  rw [actualNormalizedLoop_factor S hS hAb anchor ε hε D19 p,hk,
    zpow_mul,zpow_natCast,actualNormalizedGenerator_pow_order S hS hAb anchor ε hε D19 hlink,one_zpow]

theorem actualNormalizedLoopHom_link_mod_zero
    (D19 : GG19Data (ASDGeometry.endKnot (K:=K) true) anchor)
    (hlink : actualLoopLinking _ anchor D19 (originalPositiveLoop S hS hAb anchor ε hε)=1)
    (g : ActualLoopGroup S hS hAb anchor ε hε)
    (hz : (actualBasedLink S hS hAb anchor ε hε D19 g : ZMod nu)=0) :
    actualNormalizedLoopHom S hS hAb anchor ε hε g=1 := by
  obtain ⟨p,hp⟩ := Quotient.exists_rep (FundamentalGroup.toPath g)
  have hg : FundamentalGroup.fromPath ⟦p⟧=g := congrArg FundamentalGroup.fromPath hp
  rw [← hg] at hz ⊢
  change (actualExteriorAbelianInteger _ anchor D19 _
    (Additive.ofMul (Abelianization.of (FundamentalGroup.fromPath ⟦p⟧))) : ZMod nu)=0 at hz
  rw [actualExteriorAbelianInteger_loop] at hz
  exact actualNormalizedLoopOperator_link_mod_zero S hS hAb anchor ε hε D19 hlink p hz
#print axioms actualNormalizedGenerator_full_inverse
#print axioms actualNormalizedGenerator_pow_order
#print axioms actualNormalizedLoopOperator_link_mod_zero
#print axioms actualNormalizedLoopHom_link_mod_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ActualRootReadout
