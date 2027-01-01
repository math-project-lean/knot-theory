import CT09ActualPrismAbsoluteChain
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualPositiveCapFilling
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

open CT09ActualPrismAbsoluteChain CT01OriginalCT08SelectedClockReceiver
open CT01ActualOutgoingAbsCoordinate CT01LiteralIntegralRationalAbsolute
open KnotHolonomy.ContractRevision20261026 NativeActualOriginalSourceFundamentalCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczCircle

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "X" => ActualTwoCapAttachment x d G
local notation "Y" => OriginalSigma x d G
local notation "V" => ambientCapsOpen x d G
local notation "U" => ambientRetainedOpen x d G
local notation "J" => AmbientBoundary d.disk
local notation "R" => originalSurfacePortion x d G
local notation "T" => capAttachmentTimeOpen x d
local notation "W" => GlobalBlowup d.disk
local notation "Out" => outgoingParameterOpen x d



private theorem cap_exact_at (n : ℕ) (hn : 0 < n) :
    (chains ↥V).ExactAt n :=
  (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
    (actual_CT01_ambient_caps_positive_integral_zero x d G n hn)

private theorem cap_bounds (n : ℕ) (z : (chains ↥V).X (n+1))
    (hz : (chains ↥V).d (n+1) n z = 0) :
    ∃ v : (chains ↥V).X (n+2), (chains ↥V).d (n+2) (n+1) v = z := by
  let C := chains ↥V
  have hS : (C.sc (n+1)).Exact := cap_exact_at x d G (n+1) (by omega)
  have h0 : (C.sc (n+1)).g z = 0 := by
    change C.d (n+1) ((ComplexShape.down ℕ).next (n+1)) z = 0
    rw [ChainComplex.next_nat_succ n]
    exact hz
  obtain ⟨b,hb⟩ := (ShortComplex.moduleCat_exact_iff _).mp hS z h0
  have h : ∃ v : C.X ((ComplexShape.down ℕ).prev (n+1)),
      C.d ((ComplexShape.down ℕ).prev (n+1)) (n+1) v = z := ⟨b,hb⟩
  rw [(ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel (n+2) (n+1) from rfl)] at h
  exact h

/-- Native ∂W at the unchanged positive common cut lies in the literal two
ambient balls. Every closed integral three-chain on this exact boundary
has a fill there, using H₃ of those very caps, not the retained piece. -/
theorem actual_CT04_actual_positive_three_boundary_fills (t : T)
    (z : (chains J).X 3) (hz : (chains J).d 3 2 z = 0) :
    let := actualAmbientTopology x d G
    ∃ c : C(J,↥V), ∃ B : (chains ↥V).X 4,
      (singularSubspaceInclusion V).comp c = actualCT09PositiveBoundaryInX x d G t ∧
      (chains ↥V).d 4 3 B = (push c).f 3 z := by
  let := actualAmbientTopology x d G
  obtain ⟨c,hc⟩ := actual_CT09_positive_boundary_posts_in_caps x d G t
  have hcomm := ConcreteCategory.congr_hom ((push c).comm 3 2) z
  change (chains ↥V).d 3 2 ((push c).f 3 z) = (push c).f 2 ((chains J).d 3 2 z) at hcomm
  rw [hz,map_zero] at hcomm
  obtain ⟨B,hB⟩ := cap_bounds x d G 2 ((push c).f 3 z) hcomm
  exact ⟨c,B,ContinuousMap.ext hc,hB⟩

/-- This is the original CT04 fill-independence mechanism, in the same
actual ambient balls and integral coefficients. -/
theorem actual_CT04_ambient_cap_four_fill_difference_bounds
    (B₀ B₁ : (chains ↥V).X 4)
    (hB : (chains ↥V).d 4 3 B₀ = (chains ↥V).d 4 3 B₁) :
    ∃ v : (chains ↥V).X 5, (chains ↥V).d 5 4 v = B₀ - B₁ := by
  apply cap_bounds x d G 3
  change ((chains ↥V).d 4 3).hom (B₀-B₁) = 0
  rw [map_sub,hB,sub_self]

#print AmbientFundamentalCycle
#print axioms actual_CT04_actual_positive_three_boundary_fills
#print axioms actual_CT04_ambient_cap_four_fill_difference_bounds
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualPositiveCapFilling
