import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24BoundaryPathAction
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24CapIntegerAllBase
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21DataConsumerGG24
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry EndpointIndexContracts
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.ContractRevision20261114.ActualSmoothScalarPeriod075
open KnotHolonomy.Handoff20261011 IntegralSingularLoopClass IntegralHurewiczEquiv IntegralHurewiczLeftInverse
open KnotHolonomy.Topology.SingularTrianglePi1
open KnotHolonomy.Family KnotComplement
open GG20 GG21 GG22 GG21ActualRootReadout GG21WithinPacket GG21WithinEndpoint
open GG21OutgoingPositivePacket GG21GlobalEndTransport GG21ConjugationFunctor GG24BasedKernelInput
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (hPositive : PositiveNormalConvention S)
  (anchor : Circle) (D20 : GG20Data x d S anchor) (D22 : GG22Data x d)

def productionBoundaryBase : Complement d.representative :=
  endBoundary S.completion true
    (originalAnchor S hS hAb anchor (GG21Production.radius S anchor) (GG21Production.radius_pos S anchor))
    ((withinPacket S hS hAb anchor (GG21Production.radius S anchor)
      (GG21Production.radius_pos S anchor)).physicalPath 0)

include hS hPositive anchor D20 D22

/-- Original WHOLE Cartan transport vanishes on every actual cover loop.
GG21's production factory supplies its calibrated kernel internally; GG22
supplies the actual cap-cover divisibility. No hlink is a new SOURCE input. -/
theorem actualCoverPathAction_loop_one (a : ActualBoundaryCover x d n) (gamma : Path a a) :
    actualCoverPathAction x d S hAb gamma=1 := by
  let b0 := productionBoundaryBase x d S hS hAb anchor
  let p := gamma.map (actualBoundaryCoverProjection x d n).continuous
  let g : GG21Production.LoopGroup S hS hAb anchor :=
    closePathClass (endpointPathsZ b0) p
  have hk : actualBasedLink S hS hAb anchor (GG21Production.radius S anchor)
      (GG21Production.radius_pos S anchor) (D20.boundary true) g =
      projectedBoundaryLinking x d n a gamma := by
    change originalExteriorIntegerEquiv d.representative anchor (D20.boundary true)
      (degreeOneHurewiczZ b0 (Additive.ofMul (Abelianization.of
        (closePathClass (endpointPathsZ b0) p)))) = _
    rw [originalHurewicz_closed_arbitraryLoop]
    exact actualLoopLinking_eq_capInteger x d anchor (D20.boundary true) p
  have hz : (actualBasedLink S hS hAb anchor (GG21Production.radius S anchor)
      (GG21Production.radius_pos S anchor) (D20.boundary true) g : ZMod n)=0 := by
    rw [hk]
    exact D22.loops.verified_projectedBoundaryLinking_mod_zero n a gamma
  have h := actualOriginalBasedCartanAction_kernel x d S hS hAb hPositive anchor D20 g hz
  change cartanAdjointHom (Circle.exp (Multiplicative.toAdd
    (actualSmoothScalarPeriodHom S hAb true b0 g)))=1 at h
  dsimp only [g] at h
  rw [originalClosing_basechange] at h
  have hb := actualSmoothScalarPeriodHom_basepoint S hAb true
    (endpointPathsZ b0 ((actualBoundaryCoverProjection x d n) a)).symm
    (FundamentalGroup.fromPath ⟦p⟧)
  have hc := congrArg (fun z : Multiplicative ℝ => cartanAdjointHom (Circle.exp (Multiplicative.toAdd z))) hb
  exact hc.symm.trans h

theorem actualCoverPathAction_independent {a b : ActualBoundaryCover x d n}
    (p q : Path a b) :
    actualCoverPathAction x d S hAb p=actualCoverPathAction x d S hAb q := by
  have h := actualCoverPathAction_loop_one x d S hS hAb hPositive anchor D20 D22 a (p.trans q.symm)
  rw [actualCoverPathAction_trans,actualCoverPathAction_symm] at h
  exact mul_inv_eq_one.mp h

theorem actualChosenCoverModelFrame_readback (a : ActualBoundaryCover x d n)
    (p : Path (actualBoundaryCoverBasepoint x d n) a) :
    actualChosenCoverModelFrame x d S hAb a = actualCoverPathAction x d S hAb p :=
  actualCoverPathAction_independent x d S hS hAb hPositive anchor D20 D22 _ p

omit D22 in
/-- Internal production caller consumes the completed literal cover packet. -/
theorem actualCoverPathAction_independent_ofOriginal {a b : ActualBoundaryCover x d n}
    (p q : Path a b) :
    actualCoverPathAction x d S hAb p=actualCoverPathAction x d S hAb q :=
  actualCoverPathAction_independent x d S hS hAb hPositive anchor D20 (GG22Data.ofOriginal x d) p q

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24.actualCoverPathAction_loop_one
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24.actualCoverPathAction_independent_ofOriginal
