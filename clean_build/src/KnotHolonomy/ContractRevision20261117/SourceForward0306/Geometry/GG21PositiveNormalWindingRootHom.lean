import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWindingRootCircle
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


abbrev ActualLoopGroup := FundamentalGroup
  (KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K:=K) true))
  (endBoundary S.completion true (originalAnchor S hS hAb anchor ε hε)
    ((withinPacket S hS hAb anchor ε hε).physicalPath 0))

def actualNormalizedLoopHom : ActualLoopGroup S hS hAb anchor ε hε →*
    (AdjointModel ≃ₗ[ℝ] AdjointModel) :=
  let D := withinPacket S hS hAb anchor ε hε
  (sameFrameOperator (actualInitialFrame S hS hAb anchor ε hε)).comp
    (originalEndLoopTransportHom S hAb true (originalAnchor S hS hAb anchor ε hε)
      (D.physicalPath 0) (withinPacket_domain S hS hAb anchor ε hε 0).1)

def actualBasedLink (D19 : GG19Data (ASDGeometry.endKnot (K:=K) true) anchor)
    (g : ActualLoopGroup S hS hAb anchor ε hε) : ℤ :=
  actualExteriorAbelianInteger _ anchor D19 _ (Additive.ofMul (Abelianization.of g))

theorem actualBasedLink_mul (D19 : GG19Data (ASDGeometry.endKnot (K:=K) true) anchor)
    (g h : ActualLoopGroup S hS hAb anchor ε hε) :
    actualBasedLink S hS hAb anchor ε hε D19 (g*h)=
      actualBasedLink S hS hAb anchor ε hε D19 g + actualBasedLink S hS hAb anchor ε hε D19 h := by
  unfold actualBasedLink
  rw [map_mul]
  exact (actualExteriorAbelianInteger _ anchor D19 _).map_add
    (Additive.ofMul (Abelianization.of g)) (Additive.ofMul (Abelianization.of h))

theorem actualBasedLink_one (D19 : GG19Data (ASDGeometry.endKnot (K:=K) true) anchor) :
    actualBasedLink S hS hAb anchor ε hε D19 1=0 := by
  unfold actualBasedLink
  rw [map_one]
  exact map_zero _

def actualGroupLowerCoefficient (g : ActualLoopGroup S hS hAb anchor ε hε) : ℂ :=
  operatorLowerCoefficient (fun v => actualNormalizedLoopHom S hS hAb anchor ε hε g v)

theorem actualGroupLowerCoefficient_eq
    (D19 : GG19Data (ASDGeometry.endKnot (K:=K) true) anchor)
    (hlink : actualLoopLinking _ anchor D19 (originalPositiveLoop S hS hAb anchor ε hε)=1)
    (g : ActualLoopGroup S hS hAb anchor ε hε) :
    actualGroupLowerCoefficient S hS hAb anchor ε hε g=
      ((lowerGeneratorCharacter omega)⁻¹)^actualBasedLink S hS hAb anchor ε hε D19 g := by
  obtain ⟨p,hp⟩ := Quotient.exists_rep (FundamentalGroup.toPath g)
  have hg : FundamentalGroup.fromPath ⟦p⟧=g := congrArg FundamentalGroup.fromPath hp
  rw [← hg]
  change operatorLowerCoefficient (fun v => actualNormalizedLoopOperator S hS hAb anchor ε hε p v)=
    ((lowerGeneratorCharacter omega)⁻¹)^
      actualExteriorAbelianInteger _ anchor D19 _ (Additive.ofMul (Abelianization.of (FundamentalGroup.fromPath ⟦p⟧)))
  rw [actualExteriorAbelianInteger_loop]
  exact actualNormalizedLoop_coefficient S hS hAb anchor ε hε D19 hlink p

theorem actualEta_ne_zero : (lowerGeneratorCharacter omega)⁻¹≠0 := by
  have hn : ‖(lowerGeneratorCharacter omega)⁻¹‖=1 := by
    rw [norm_inv,lowerGeneratorCharacter_norm,inv_one]
  intro hz
  rw [hz,norm_zero] at hn
  norm_num at hn

/-- Defined by the actual whole physical operator's lower matrix coefficient,
not by eta to the signed link. The latter is the proved readback theorem. -/
def actualRootCircleHom
    (D19 : GG19Data (ASDGeometry.endKnot (K:=K) true) anchor)
    (hlink : actualLoopLinking _ anchor D19 (originalPositiveLoop S hS hAb anchor ε hε)=1) :
    ActualLoopGroup S hS hAb anchor ε hε →* Circle where
  toFun g := ⟨actualGroupLowerCoefficient S hS hAb anchor ε hε g,
    mem_sphere_zero_iff_norm.mpr (by
      rw [actualGroupLowerCoefficient_eq S hS hAb anchor ε hε D19 hlink g,
        norm_zpow,norm_inv,lowerGeneratorCharacter_norm,inv_one,one_zpow])⟩
  map_one' := by
    apply Subtype.ext
    change actualGroupLowerCoefficient S hS hAb anchor ε hε 1=1
    rw [actualGroupLowerCoefficient_eq S hS hAb anchor ε hε D19 hlink,
      actualBasedLink_one,zpow_zero]
  map_mul' g h := by
    apply Subtype.ext
    change actualGroupLowerCoefficient S hS hAb anchor ε hε (g*h)=
      actualGroupLowerCoefficient S hS hAb anchor ε hε g * actualGroupLowerCoefficient S hS hAb anchor ε hε h
    simp only [actualGroupLowerCoefficient_eq S hS hAb anchor ε hε D19 hlink,
      actualBasedLink_mul,zpow_add₀ actualEta_ne_zero]

theorem actualRootCircleHom_readout
    (D19 : GG19Data (ASDGeometry.endKnot (K:=K) true) anchor)
    (hlink : actualLoopLinking _ anchor D19 (originalPositiveLoop S hS hAb anchor ε hε)=1)
    (g : ActualLoopGroup S hS hAb anchor ε hε) :
    (actualRootCircleHom S hS hAb anchor ε hε D19 hlink g : ℂ)=
      (actualPositiveLowerCircle S hS hAb anchor ε hε : ℂ)^actualBasedLink S hS hAb anchor ε hε D19 g := by
  change actualGroupLowerCoefficient S hS hAb anchor ε hε g=
    actualPositiveLowerCoefficient S hS hAb anchor ε hε ^ _
  rw [actualGroupLowerCoefficient_eq S hS hAb anchor ε hε D19 hlink,
    actualPositiveLowerCoefficient_eq]
#print axioms actualNormalizedLoopHom
#print axioms actualGroupLowerCoefficient_eq
#print axioms actualRootCircleHom
#print axioms actualRootCircleHom_readout
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ActualRootReadout
