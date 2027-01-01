import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWindingRootReceiver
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

def actualLoopLowerCircle
    (D19 : GG19Data (ASDGeometry.endKnot (K:=K) true) anchor)
    (hlink : actualLoopLinking _ anchor D19 (originalPositiveLoop S hS hAb anchor ε hε)=1)
    (p : Path (endBoundary S.completion true (originalAnchor S hS hAb anchor ε hε)
      ((withinPacket S hS hAb anchor ε hε).physicalPath 0))
      (endBoundary S.completion true (originalAnchor S hS hAb anchor ε hε)
      ((withinPacket S hS hAb anchor ε hε).physicalPath 0))) : Circle :=
  ⟨operatorLowerCoefficient (fun v => actualNormalizedLoopOperator S hS hAb anchor ε hε p v),
    mem_sphere_zero_iff_norm.mpr (by
      rw [actualNormalizedLoop_coefficient S hS hAb anchor ε hε D19 hlink p,
        norm_zpow,norm_inv,lowerGeneratorCharacter_norm,inv_one,one_zpow])⟩

theorem actualLoopLowerCircle_coefficient
    (D19 : GG19Data (ASDGeometry.endKnot (K:=K) true) anchor)
    (hlink : actualLoopLinking _ anchor D19 (originalPositiveLoop S hS hAb anchor ε hε)=1)
    (p : Path (endBoundary S.completion true (originalAnchor S hS hAb anchor ε hε)
      ((withinPacket S hS hAb anchor ε hε).physicalPath 0))
      (endBoundary S.completion true (originalAnchor S hS hAb anchor ε hε)
      ((withinPacket S hS hAb anchor ε hε).physicalPath 0))) :
    (actualLoopLowerCircle S hS hAb anchor ε hε D19 hlink p : ℂ)=
      (actualPositiveLowerCircle S hS hAb anchor ε hε : ℂ)^actualLoopLinking _ anchor D19 p := by
  change operatorLowerCoefficient (fun v => actualNormalizedLoopOperator S hS hAb anchor ε hε p v)=
    actualPositiveLowerCoefficient S hS hAb anchor ε hε ^ _
  rw [actualNormalizedLoop_coefficient S hS hAb anchor ε hε D19 hlink p,
    actualPositiveLowerCoefficient_eq]
#print axioms actualLoopLowerCircle
#print axioms actualLoopLowerCircle_coefficient

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ActualRootReadout
