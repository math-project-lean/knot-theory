import P040CT08CoefficientBridge

universe uRaw36
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 6000
open Set CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040CT08
open DG01 DG01.RationalCap

/-- Same absolute integer-to-rational map, with the retained CT01 identity
comparison isomorphisms removed by native_homology_comparison. -/
theorem native_absolute_coefficient (Y : TopCat.{0}) (k : ℕ) :
    CT01LiteralIntegralRationalAbsolute.integerToRationalAbsoluteH Y k =
      P040OriginalX.homologyCoefficientMap Y k := by
  change HomologicalComplex.homologyMap (basisCoefficientChain Y) k ≫
    ((CT01LiteralIntegralRationalAbsolute.asIntegerHomologyNat k).app (awQChains Y)).hom = _
  rw [native_homology_comparison]
  rfl

open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open GP031045V2 GP031050
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
variable (C : CT06Data x d n raw) (D : CT09Data x d n raw C)

theorem integralSurface_selected (T : TopologyData d.disk) (hT : T.Conditions) :
    (P040OriginalX.homologyCoefficientMap (TopCat.of (OriginalSigma x d raw.completion)) 2).hom
      (D.integralSurface T hT) = CT09Packet.selectedClass x d n raw := by
  rw [←native_absolute_coefficient]
  exact D.integralSurface_coefficient T hT

#print axioms native_absolute_coefficient
#print axioms integralSurface_selected
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040CT08
