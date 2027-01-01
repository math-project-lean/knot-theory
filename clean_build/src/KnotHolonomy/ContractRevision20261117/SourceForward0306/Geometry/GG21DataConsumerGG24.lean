import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21Data
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24BasedKernelInput
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry EndpointIndexContracts
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open GG21ActualRootReadout GG21WithinPacket GG21WithinEndpoint GG21OutgoingPositivePacket GG21GlobalEndTransport

theorem physical_operator_eq_one_of_same_frame
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : AdjointModel ≃ₗᵢ[ℝ] V) (T : V ≃ₗᵢ[ℝ] V)
    (h : sameFrameOperator e T=1) : T=1 := by
  apply LinearIsometryEquiv.ext
  intro v
  have hv := congrArg (fun U : AdjointModel ≃ₗ[ℝ] AdjointModel => U (e.symm v)) h
  change e.symm (T (e (e.symm v)))=e.symm v at hv
  rw [e.apply_symm_apply] at hv
  exact e.symm.injective hv

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hAb : AbelianBoundary S) (hPositive : PositiveNormalConvention S)
    (anchor : Circle) (D20 : GG20Data x d S anchor)

def originalBasedPhysicalAction : GG21Production.LoopGroup S hS hAb anchor →*
    (Fiber S.bundle ((withinPacket S hS hAb anchor (GG21Production.radius S anchor)
      (GG21Production.radius_pos S anchor)).physicalPath 0) ≃ₗᵢ[ℝ]
     Fiber S.bundle ((withinPacket S hS hAb anchor (GG21Production.radius S anchor)
      (GG21Production.radius_pos S anchor)).physicalPath 0)) :=
  originalEndLoopTransportHom S hAb true
    (originalAnchor S hS hAb anchor (GG21Production.radius S anchor) (GG21Production.radius_pos S anchor))
    ((withinPacket S hS hAb anchor (GG21Production.radius S anchor) (GG21Production.radius_pos S anchor)).physicalPath 0)
    (withinPacket_domain S hS hAb anchor (GG21Production.radius S anchor) (GG21Production.radius_pos S anchor) 0).1

/-- GG24 consumes the packet on the actual produced base. The conclusion is
the WHOLE given-connection action in its original fibre, not a root coefficient.
Transport to other basepoints remains the distinct GG24 basechange step. -/
theorem originalBasedPhysicalAction_kernel
    (D21 : GG21Data x d S hS hAb hPositive anchor D20)
    (g : GG21Production.LoopGroup S hS hAb anchor)
    (hz : (actualBasedLink S hS hAb anchor (GG21Production.radius S anchor)
      (GG21Production.radius_pos S anchor) (D20.boundary true) g : ZMod n)=0) :
    originalBasedPhysicalAction x d S hS hAb anchor g=1 := by
  apply physical_operator_eq_one_of_same_frame
    (actualInitialFrame S hS hAb anchor (GG21Production.radius S anchor) (GG21Production.radius_pos S anchor))
  exact D21.whole_operator_kernel g hz

/- Production caller: no new D19, calibration or transport premise. -/
include hPositive in
theorem actualOriginalBasedPhysicalAction_kernel
    (g : GG21Production.LoopGroup S hS hAb anchor)
    (hz : (actualBasedLink S hS hAb anchor (GG21Production.radius S anchor)
      (GG21Production.radius_pos S anchor) (D20.boundary true) g : ZMod n)=0) :
    originalBasedPhysicalAction x d S hS hAb anchor g=1 :=
  originalBasedPhysicalAction_kernel x d S hS hAb hPositive anchor D20
    (GG21Data.ofActual x d S hS hAb hPositive anchor D20) g hz
#print axioms originalBasedPhysicalAction
#print axioms originalBasedPhysicalAction_kernel
#print axioms actualOriginalBasedPhysicalAction_kernel
open GG21PhysicalCoefficient GG21ConjugationFunctor GG21DiagonalAdjoint

include hPositive in
theorem actualOriginalBasedCartanAction_kernel
    (g : GG21Production.LoopGroup S hS hAb anchor)
    (hz : (actualBasedLink S hS hAb anchor (GG21Production.radius S anchor)
      (GG21Production.radius_pos S anchor) (D20.boundary true) g : ZMod n)=0) :
    cartanAdjointHom (originalFundamentalCircleCharacter S hAb true
      (endBoundary S.completion true
        (originalAnchor S hS hAb anchor (GG21Production.radius S anchor) (GG21Production.radius_pos S anchor))
        ((withinPacket S hS hAb anchor (GG21Production.radius S anchor)
          (GG21Production.radius_pos S anchor)).physicalPath 0)) g)=1 := by
  let D := withinPacket S hS hAb anchor (GG21Production.radius S anchor) (GG21Production.radius_pos S anchor)
  let e := originalAdjointEndFrame S.bundle true (D.physicalPath 0)
    (withinPacket_domain S hS hAb anchor (GG21Production.radius S anchor) (GG21Production.radius_pos S anchor) 0).1
  have h := actualOriginalBasedPhysicalAction_kernel x d S hS hAb hPositive anchor D20 g hz
  apply LinearIsometryEquiv.ext
  intro v
  have hv := congrArg (fun T => T (e.symm v)) h
  change e.symm (cartanAdjoint _ (e (e.symm v)))=e.symm v at hv
  rw [e.apply_symm_apply] at hv
  exact e.symm.injective hv
#print axioms actualOriginalBasedCartanAction_kernel

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24BasedKernelInput
