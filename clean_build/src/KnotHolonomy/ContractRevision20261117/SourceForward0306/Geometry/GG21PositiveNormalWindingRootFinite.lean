import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWindingRootHom
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26RootPowers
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



/- Exact order is not asserted. This uses the original finite action on the
original lower root and works for nonprimitive ell and nu=1. -/
include S anchor in
theorem actualLowerGenerator_pow_order : (lowerGeneratorCharacter omega)^nu=1 := by
  have h := GG26.originalFiniteIsometry_lower_nat S.bundle
    (S.atlas.charts (positiveAxisSurface (d:=d) anchor)) nu 1
  rw [ZMod.natCast_self,GG26.originalFiniteIsometry_zero] at h
  change originalNativeLowerRoot 1=originalNativeLowerRoot ((lowerGeneratorCharacter omega)^nu*1) at h
  have he := congrArg (fun v : AdjointModel => modelMatrix v 1 0) h
  simpa only [originalNativeLowerRoot_lower_entry,mul_one] using he.symm

include S anchor in
theorem actualEta_pow_order : ((lowerGeneratorCharacter omega)⁻¹)^nu=1 := by
  rw [inv_pow,actualLowerGenerator_pow_order S anchor,inv_one]

/-- Minimal actual GG23-use: every loop in the signed-link mod-nu kernel has
trivial ACTUAL root character. No exact-order or coprimality premise. -/
theorem actualRootCircleHom_link_multiple_one
    (D19 : GG19Data (ASDGeometry.endKnot (K:=K) true) anchor)
    (hlink : actualLoopLinking _ anchor D19 (originalPositiveLoop S hS hAb anchor ε hε)=1)
    (g : ActualLoopGroup S hS hAb anchor ε hε) (k : ℤ)
    (hk : actualBasedLink S hS hAb anchor ε hε D19 g=(nu:ℤ)*k) :
    actualRootCircleHom S hS hAb anchor ε hε D19 hlink g=1 := by
  apply Subtype.ext
  change actualGroupLowerCoefficient S hS hAb anchor ε hε g=1
  rw [actualGroupLowerCoefficient_eq S hS hAb anchor ε hε D19 hlink,hk,
    zpow_mul,zpow_natCast,actualEta_pow_order S anchor,one_zpow]
#print axioms actualLowerGenerator_pow_order
#print axioms actualEta_pow_order
#print axioms actualRootCircleHom_link_multiple_one

theorem actualRootCircleHom_link_mod_zero
    (D19 : GG19Data (ASDGeometry.endKnot (K:=K) true) anchor)
    (hlink : actualLoopLinking _ anchor D19 (originalPositiveLoop S hS hAb anchor ε hε)=1)
    (g : ActualLoopGroup S hS hAb anchor ε hε)
    (hz : (actualBasedLink S hS hAb anchor ε hε D19 g : ZMod nu)=0) :
    actualRootCircleHom S hS hAb anchor ε hε D19 hlink g=1 := by
  have hd : (nu:ℤ) ∣ actualBasedLink S hS hAb anchor ε hε D19 g :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  obtain ⟨k,hk⟩ := hd
  exact actualRootCircleHom_link_multiple_one S hS hAb anchor ε hε D19 hlink g k hk
#print axioms actualRootCircleHom_link_mod_zero

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ActualRootReadout
