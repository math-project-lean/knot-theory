import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWindingRootReadout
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

def sameFrameOperator {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : AdjointModel ≃ₗᵢ[ℝ] V) : (V ≃ₗᵢ[ℝ] V) →* (AdjointModel ≃ₗ[ℝ] AdjointModel) where
  toFun T := ((e.trans T).trans e.symm).toLinearEquiv
  map_one' := by
    apply LinearEquiv.ext
    intro v
    exact e.symm_apply_apply v
  map_mul' T U := by
    apply LinearEquiv.ext
    intro v
    change e.symm (T (U (e v)))=e.symm (T (e (e.symm (U (e v)))))
    rw [e.apply_symm_apply]

/-- Internal algebra receiver. Its factor premise is an operator equality,
not a newly postulated SOURCE transport conclusion. Actual use below is supplied
by originalEndLoopTransport_factor. -/
theorem sameFrame_factor_coefficient {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : AdjointModel ≃ₗᵢ[ℝ] V) (T P : V ≃ₗᵢ[ℝ] V) (n : ℤ)
    (hfactor : T=P^n) (a : ℂ) (ha : a≠0)
    (hP : ∀ c, sameFrameOperator e P (originalNativeLowerRoot c)=originalNativeLowerRoot (a*c)) :
    operatorLowerCoefficient (fun v => sameFrameOperator e T v)=a^n := by
  rw [hfactor,map_zpow]
  exact actual_coefficient_zpow (sameFrameOperator e P) a ha hP n

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (hAb : AbelianBoundary S)
  (anchor : Circle) (ε : ℝ) (hε : 0<ε)

def actualInitialFrame : AdjointModel ≃ₗᵢ[ℝ]
    Fiber S.bundle ((withinPacket S hS hAb anchor ε hε).physicalPath 0) :=
  let D := withinPacket S hS hAb anchor ε hε
  (GG17FrameInput.actualFrame S hS hAb (positiveAxisSurface (d:=d) anchor)
    (positiveAxisPoint S anchor) (positiveAxisPoint_strictTail S anchor) D.start.val (D.lift_domain 0)).trans
    ((S.atlas.charts (positiveAxisSurface (d:=d) anchor)).fiberIsometry D.start).symm

theorem actualInitialFrame_readback (v : AdjointModel) :
    actualInitialFrame S hS hAb anchor ε hε v=normalizedInitial S hS hAb anchor ε hε v := rfl

def actualNormalizedLoopOperator
    (p : Path (endBoundary S.completion true (originalAnchor S hS hAb anchor ε hε)
      ((withinPacket S hS hAb anchor ε hε).physicalPath 0))
      (endBoundary S.completion true (originalAnchor S hS hAb anchor ε hε)
      ((withinPacket S hS hAb anchor ε hε).physicalPath 0))) :
    AdjointModel ≃ₗ[ℝ] AdjointModel :=
  let D := withinPacket S hS hAb anchor ε hε
  sameFrameOperator (actualInitialFrame S hS hAb anchor ε hε)
    (originalEndLoopTransportHom S hAb true (originalAnchor S hS hAb anchor ε hε)
      (D.physicalPath 0) (withinPacket_domain S hS hAb anchor ε hε 0).1
      (FundamentalGroup.fromPath ⟦p⟧))

theorem actualNormalizedLoopOperator_positive (v : AdjointModel) :
    actualNormalizedLoopOperator S hS hAb anchor ε hε
      (originalPositiveLoop S hS hAb anchor ε hε) v=
      normalizedGlobalPositiveReturn S hS hAb anchor ε hε v := rfl

#print axioms sameFrame_factor_coefficient
#print axioms actualInitialFrame
#print axioms actualNormalizedLoopOperator_positive
open GG21 GG18 GG19 GG20

def actualNormalizedGenerator : AdjointModel ≃ₗ[ℝ] AdjointModel :=
  let D := withinPacket S hS hAb anchor ε hε
  let x := endBoundary S.completion true (originalAnchor S hS hAb anchor ε hε) (D.physicalPath 0)
  sameFrameOperator (actualInitialFrame S hS hAb anchor ε hε)
    (originalEndCircleAction S true (D.physicalPath 0)
      (withinPacket_domain S hS hAb anchor ε hε 0).1
      (Additive.toMul (exteriorCircleCharacterOnH1 _ x
        (originalFundamentalCircleCharacter S hAb true x)
        (originalExteriorPositiveMeridianClass _ anchor))))

theorem actualNormalizedLoop_factor
    (D19 : GG19Data (ASDGeometry.endKnot (K:=K) true) anchor)
    (p : Path (endBoundary S.completion true (originalAnchor S hS hAb anchor ε hε)
      ((withinPacket S hS hAb anchor ε hε).physicalPath 0))
      (endBoundary S.completion true (originalAnchor S hS hAb anchor ε hε)
      ((withinPacket S hS hAb anchor ε hε).physicalPath 0))) :
    actualNormalizedLoopOperator S hS hAb anchor ε hε p=
      actualNormalizedGenerator S hS hAb anchor ε hε ^ actualLoopLinking _ anchor D19 p := by
  have hf := originalEndLoopTransport_factor S hAb true
    (originalAnchor S hS hAb anchor ε hε)
    ((withinPacket S hS hAb anchor ε hε).physicalPath 0)
    (withinPacket_domain S hS hAb anchor ε hε 0).1 anchor D19 p
  have hh := congrArg (sameFrameOperator (actualInitialFrame S hS hAb anchor ε hε)) hf
  simpa only [actualNormalizedLoopOperator,actualNormalizedGenerator,map_zpow] using hh

/-- The only remaining calibration input here is the integer of the ACTUAL
positive loop. It is not a new physical transport or lower-character premise. -/
theorem actualNormalizedGenerator_lower
    (D19 : GG19Data (ASDGeometry.endKnot (K:=K) true) anchor)
    (hlink : actualLoopLinking _ anchor D19 (originalPositiveLoop S hS hAb anchor ε hε)=1)
    (c : ℂ) :
    actualNormalizedGenerator S hS hAb anchor ε hε (originalNativeLowerRoot c)=
      originalNativeLowerRoot ((lowerGeneratorCharacter omega)⁻¹*c) := by
  have hf := actualNormalizedLoop_factor S hS hAb anchor ε hε D19
    (originalPositiveLoop S hS hAb anchor ε hε)
  rw [hlink,zpow_one] at hf
  rw [← hf,actualNormalizedLoopOperator_positive,normalizedGlobalPositiveReturn_eq_inverse]
  exact actual_inverse_generator_originalLowerRoot S.bundle
    (S.atlas.charts (positiveAxisSurface (d:=d) anchor)) c

theorem actualNormalizedLoop_coefficient
    (D19 : GG19Data (ASDGeometry.endKnot (K:=K) true) anchor)
    (hlink : actualLoopLinking _ anchor D19 (originalPositiveLoop S hS hAb anchor ε hε)=1)
    (p : Path (endBoundary S.completion true (originalAnchor S hS hAb anchor ε hε)
      ((withinPacket S hS hAb anchor ε hε).physicalPath 0))
      (endBoundary S.completion true (originalAnchor S hS hAb anchor ε hε)
      ((withinPacket S hS hAb anchor ε hε).physicalPath 0))) :
    operatorLowerCoefficient (fun v => actualNormalizedLoopOperator S hS hAb anchor ε hε p v)=
      ((lowerGeneratorCharacter omega)⁻¹)^actualLoopLinking _ anchor D19 p := by
  rw [actualNormalizedLoop_factor]
  apply actual_coefficient_zpow
  · have hn : ‖(lowerGeneratorCharacter omega)⁻¹‖=1 := by
      rw [norm_inv,lowerGeneratorCharacter_norm,inv_one]
    intro hz
    rw [hz,norm_zero] at hn
    norm_num at hn
  · exact actualNormalizedGenerator_lower S hS hAb anchor ε hε D19 hlink
#print axioms actualNormalizedLoop_factor
#print axioms actualNormalizedGenerator_lower
#print axioms actualNormalizedLoop_coefficient

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ActualRootReadout
