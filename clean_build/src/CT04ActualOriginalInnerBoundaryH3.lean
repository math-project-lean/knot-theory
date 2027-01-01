import CT04ActualInnerChartSphere
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualOriginalInnerBoundaryH3
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualIncomingAttachment001 SourceOpenCollarGluing SourceTruncatedCollarGluing
open GP031045V2 GP031047 GP031048 GP031049 GP031050 GP031053 GP031055 GP031058
open CT01CurrentActualAmbientOpenCover CT01CurrentAmbientRetainedOpenSDR
open CT01OutgoingSameSeamSupportedChain CT01OutgoingCutSignedClosure
open CT01ActualIntegralWToClosedH2 CT09ActualPositiveCapEndpoint
open CategoryTheory.Limits
attribute [local instance] quotientTopology

open CT09SamePrismNaturality
open CT09ActualCapResidualBounds CT01LiteralRetainedW
open CT09SignedActualResidualPrism CT09ActualThetaClip CT09RetainedCappingBoundary
open CT09ActualPositiveCapEndpoint CT09ActualSignedSeamReadback CT09ActualBoundaryCancel
open CT09ExactHsCoreReadback CT01OriginalRetainedSignedSuppliers CT01OriginalRetainedCylinderRestriction
open CT01OriginalClockPrismLocalization CT01OriginalIncomingExactSeamFill
open EndpointIndexContracts

open CT09ActualPrismAbsoluteChain CT04ActualPositiveCapFilling
open CT01ActualOutgoingAbsCoordinate CT01LiteralIntegralRationalAbsolute
open KnotHolonomy.ContractRevision20261026 NativeActualOriginalSourceFundamentalCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczCircle

open CT04OriginalSignedCubeCallsite
open KnotHolonomy.Geometry.SurfaceLocalGeometry

open KnotHolonomy.ContractRevision20261029.ActualAmbientCoreTopology
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open CT01CurrentFixedClockSeamHomeomorph
open _root_.Topology




open KnotHolonomy.Unknotting.KnotType
open NativeActualBoundaryCapHomology
open KnotHolonomy.ContractRevision20261027.NativeActualBlowdownPairComparison
open CT04ActualInnerChartSphere

variable {K : Representative} (d : ImmersedDisk K)
local notation "W" => GlobalBlowup d
local notation "J" => OriginalBoundary d
local notation "Chart" => (punctureGeometry d).chart

/-- The literal inner sphere of the original W boundary, after the
original boundary inclusion. -/
def actualInnerBoundaryToW : C(UnitS3,W) :=
  (singularSubspaceInclusion J).comp
    ⟨originalInnerBoundaryMap d,originalInnerBoundaryMap_continuous d⟩

/-- The actual ambient blowdown into the actual removed-center complement.
The center is the original puncture chart evaluated at literal zero. -/
def actualWToRemovedCenterComplement : C(W,↥(({Chart 0}:Set E4)ᶜ)) := by
  let bw := actualGlobalBlowdownToShellMap d
  let f := (singularSubspaceInclusion (PuncturedSpace d)).comp bw
  have hc : Chart 0 ∈ coordinateBall Chart (punctureGeometry d).radius :=
    ⟨0,Metric.mem_ball_self (punctureGeometry d).radius_pos,rfl⟩
  have hf (w : W) : f w ∈ ({Chart 0}:Set E4)ᶜ := by
    intro h
    change (bw w).val = Chart 0 at h
    exact (bw w).property.2 (h.symm ▸ hc)
  exact ⟨fun w => ⟨f w,hf w⟩,f.continuous.subtype_mk hf⟩

/-- The composing post of the actual inner sphere is exactly the frozen
original puncture chart at radius r, proving injectivity on native H3
into the actual W. No positivity or fundamental class is assumed. -/
theorem actual_CT04_inner_boundary_H3_injective :
    Injective (integralSingularHomologyMap 3 (actualInnerBoundaryToW d)) := by
  let r := (punctureGeometry d).radius
  obtain ⟨s,hs,hi⟩ := literal_chart_unit_sphere_h3_injective Chart r
    (punctureGeometry d).radius_pos (punctureGeometry d).chart_ball
  let f := actualWToRemovedCenterComplement d
  let j := actualInnerBoundaryToW d
  have eq : f.comp j = s := by
    apply ContinuousMap.ext
    intro θ
    apply Subtype.ext
    change (globalBlowdownToShell d
      (globalInnerCollar d (θ,globalCollarTimeZero d))).val = (s θ).val
    rw [globalInnerCollar_zero_blowdown,hs]
    rfl
  have hc : Injective (integralSingularHomologyMap 3 (f.comp j)) := eq.symm ▸ hi
  rw [integralSingularHomologyMap_comp] at hc
  intro a b h
  apply hc
  exact congrArg (integralSingularHomologyMap 3 f) h

#print axioms actual_CT04_inner_boundary_H3_injective
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualOriginalInnerBoundaryH3
