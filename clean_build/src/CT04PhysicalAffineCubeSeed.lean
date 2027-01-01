import CT04ActualXRationalSamePointUniqueness
import CT04OriginalCubeNativePrimitive
import CT04SamePrimalRationalTop
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04PhysicalAffineCubeSeed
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


open CT04OriginalCubeNativePrimitive
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass
open CT04ActualInnerChartSphere

section Dilation
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "ZP" => ({(0:E)}:Set E)ᶜ

def nativeDilation (r : ℝ) : C(E,E) :=
  ⟨fun z => r • z,continuous_const.smul continuous_id⟩

theorem nativeDilation_maps (r : ℝ) (hr : 0 < r) : MapsTo (nativeDilation (E:=E) r) ZP ZP := by
  intro z hz e
  exact (smul_ne_zero hr.ne' hz) e

/-- Actual positive coordinate scaling cannot change the integral local
four-class. The homotopy takes place in the literal puncture complement. -/
theorem literal_positive_dilation_local_four_identity (r : ℝ) (hr : 0 < r) :
    integralRelativeHomologyMap 4 (nativeDilation r) (nativeDilation_maps (E:=E) r hr) =
      LinearMap.id := by
  let Q : Set E := ZP
  let f := nativeDilation (E:=E) r
  let hf := nativeDilation_maps (E:=E) r hr
  have h1 : MapsTo (ContinuousMap.id E) Q Q := fun _ h => h
  let a : C(unitInterval × ↥Q,ℝ) :=
    ⟨fun w => (1-w.1.val)*r + w.1.val,by fun_prop⟩
  have pos (w : unitInterval × ↥Q) : 0 < a w := by
    change 0 < (1-w.1.val)*r + w.1.val
    rcases lt_or_eq_of_le w.1.property.2 with h|h
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) hr) w.1.property.1
    · rw [h]; norm_num
  let H0 : C(unitInterval × ↥Q,E) :=
    ⟨fun w => a w • w.2.val,a.continuous.smul (continuous_subtype_val.comp continuous_snd)⟩
  have nz (w : unitInterval × ↥Q) : H0 w ∈ Q :=
    smul_ne_zero (pos w).ne' w.2.property
  let H : C(unitInterval × ↥Q,↥Q) := ⟨fun w => ⟨H0 w,nz w⟩,H0.continuous.subtype_mk nz⟩
  have ho : (singularPairRestriction f hf).Homotopic
      (singularPairRestriction (ContinuousMap.id E) h1) := by
    refine ⟨⟨H,?_,?_⟩⟩
    · intro p
      apply Subtype.ext
      change ((1-(0:ℝ))*r+0) • p.val = r • p.val
      simp
    · intro p
      apply Subtype.ext
      change ((1-(1:ℝ))*r+1) • p.val = p.val
      simp
  let : Subsingleton (integralSingularHomology 4 E) :=
    integralSingularHomology_subsingleton_of_contractible 4 (by decide) E
  exact (integralRelativeHomologyMap_eq_of_restriction_homotopic 3 f
    (ContinuousMap.id E) Q Q hf h1 ho).trans (integralRelativeHomologyMap_id 4 Q)
end Dilation

/-- The freshly established primitive model is read literally, never a
rank-one generator picked with an undetermined sign. -/
theorem literal_cube_standard_coordinate_is_positive :
    ∃ e : integralLocalHomology 4 (0:E4) ≃ₗ[ℤ] ℤ,
      e actualOriginalCubeFourLocalClass = 1 :=
  by
    obtain ⟨e,he,_⟩ := actual_original_cube_four_integral_positive
    exact ⟨e,he⟩

#print axioms literal_positive_dilation_local_four_identity
#print axioms literal_cube_standard_coordinate_is_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04PhysicalAffineCubeSeed
