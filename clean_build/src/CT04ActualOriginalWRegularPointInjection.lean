import CT04ActualOriginalRelativeH4Bound
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualOriginalWRegularPointInjection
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
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientBoundaryRelativeH4
open KnotHolonomy.ContractRevision20261027.NativeActualBlowdownPairComparison
open KnotHolonomy.ContractRevision20261027.NativeActualShellLocalTransfer
open CT04ActualOriginalRelativeH4Bound CT04ActualShellPointDetector

section Algebra
variable {M : Type} [AddCommGroup M] [Module ℤ M]

/-- A surjection onto Z from a subgroup of Z has trivial kernel.
This only needs the actual integral embedding, never a rational rank
estimate or an externally chosen sign. -/
theorem int_line_surjection_from_int_subgroup_injective
    (a f : M →ₗ[ℤ] ℤ) (ha : Injective a) (hf : Surjective f) : Injective f := by
  obtain ⟨v,hv⟩ := hf 1
  apply (LinearMap.ker_eq_bot).mp
  apply le_antisymm ?_ bot_le
  intro u hu
  change f u = 0 at hu
  have mul : a v • u = a u • v := by
    apply ha
    rw [map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul]
    simpa only [Int.cast_id] using Int.mul_comm (a v) (a u)
  have value := congrArg f mul
  rw [map_zsmul,map_zsmul,hu,hv,zsmul_zero,zsmul_eq_mul,mul_one] at value
  exact (Submodule.mem_bot ℤ).2 (ha (value.symm.trans (map_zero a).symm))
end Algebra

variable {K : Representative} (d : ImmersedDisk K)
local notation "W" => GlobalBlowup d
local notation "J" => OriginalBoundary d
local notation "Shell" => PuncturedSpace d

/-- Literal identity of original support pairs at the same point q. -/
theorem originalWBoundaryPointMaps (q : W) (h : q ∉ J) :
    MapsTo (ContinuousMap.id W) J ({q}:Set W)ᶜ := by
  intro p hp ep
  change p = q at ep
  exact h (ep ▸ hp)

/-- At every unchanged genuine intrinsic interior q with singleton regular
blowdown fiber, actual W-relative integral H4 injects into its actual point
homology. The detector is the genuine shell relative transfer and the
original blowdown, not a normalization chosen on a different carrier. -/
theorem actual_CT04_original_W_regular_point_restriction_injective
    (q : W) (hq : q ∉ J)
    (hreg : globalBlowdown d q ∉ doubleImages d.map) :
    Injective (integralRelativeHomologyMap 4 (ContinuousMap.id W)
      (originalWBoundaryPointMaps d q hq)) := by
  let A := actualGlobalBlowdownToShellMap d
  let p := A q
  let SB := OriginalShellBoundary d
  let E := actualGlobalBoundaryBlowdownHomeomorph d
  have hp : (𝓡∂ 4).IsInteriorPoint p := by
    apply (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint p).mpr
    intro h
    have hs : p ∈ SB := h
    obtain ⟨w,hw⟩ := E.surjective ⟨p,hs⟩
    have ee : A w.val = A q := congrArg Subtype.val hw
    have eq : q = w.val := globalBlowdown_injective_off_double d q w.val
      (congrArg Subtype.val ee.symm) hreg
    exact hq (eq.symm ▸ w.property)
  have hA : MapsTo A J SB := actualGlobalBlowdown_intrinsicBoundary_mapsTo d
  have hP : MapsTo A ({q}:Set W)ᶜ ({p}:Set ↥Shell)ᶜ := by
    intro z hz he
    apply hz
    change A z = A q at he
    exact (globalBlowdown_injective_off_double d q z
      (congrArg Subtype.val he.symm) hreg).symm
  let i : C(↥Shell,E4) := singularSubspaceInclusion Shell
  have hI : MapsTo i ({p}:Set ↥Shell)ᶜ ({p.val}:Set E4)ᶜ := by
    intro z hz eq
    change z.val = p.val at eq
    exact hz (Subtype.ext eq)
  let hs := actualShellBoundary_to_EuclideanPoint d p hp
  let b := integralRelativeHomologyMap 4 A hA
  let c := integralRelativeHomologyMap 4 i hs
  let qMap := originalWBoundaryPointMaps d q hq
  let R := integralRelativeHomologyMap 4 (ContinuousMap.id W) qMap
  let C := integralRelativeHomologyMap 4 (i.comp A) (hI.comp hP)
  have square : c.comp b = C.comp R := by
    change (integralRelativeHomologyMap 4 i hs).comp (integralRelativeHomologyMap 4 A hA) =
      (integralRelativeHomologyMap 4 (i.comp A) (hI.comp hP)).comp
        (integralRelativeHomologyMap 4 (ContinuousMap.id W) qMap)
    rw [← integralRelativeHomologyMap_comp,← integralRelativeHomologyMap_comp]
    rfl
  have hb : Surjective b := by
    change Surjective (integralRelativeHomologyMap 4 A hA)
    rw [←actualGlobalBoundaryRelativeH4Equiv_toLinearMap]
    exact (actualGlobalBoundaryRelativeH4Equiv d).surjective
  have hc : Surjective c := actual_CT04_original_shell_point_surjectivity 4 d p hp
  let E0 := (integralRelativeConnectingEquivOfContractible 3 (by decide) ({(0:E4)}ᶜ)).trans
    ((integralPuncturedSpaceSphereHomologyEquiv E4 3).trans
      (integralSphereTopHomologyEquiv 2 E4 (by simp)))
  let shift : E4 ≃ₜ E4 := Homeomorph.addRight (-p.val)
  have shift0 : shift p.val = 0 := add_neg_cancel _
  have ht : MapsTo shift ({p.val}:Set E4)ᶜ ({(0:E4)}:Set E4)ᶜ := by
    intro z hz h
    exact hz (shift.injective (h.trans shift0.symm))
  have hs' : MapsTo shift.symm ({(0:E4)}:Set E4)ᶜ ({p.val}:Set E4)ᶜ := by
    intro z hz h
    apply hz
    change shift.symm z = p.val at h
    rw [← shift.apply_symm_apply z,h,shift0]
    rfl
  let E1 : integralLocalHomology 4 p.val ≃ₗ[ℤ] ℤ :=
    (integralRelativeHomologyHomeomorphIso 4 shift _ _ ht hs').toLinearEquiv.trans E0
  let P := E1.toLinearMap.comp (c.comp b)
  have hPsurj : Surjective P := E1.surjective.comp (hc.comp hb)
  obtain ⟨g,hg⟩ := actual_CT04_original_W_relative_H4_embeds_in_Z d
  have injP := int_line_surjection_from_int_subgroup_injective g P hg hPsurj
  intro u v huv
  apply injP
  change E1 ((c.comp b) u) = E1 ((c.comp b) v)
  rw [square]
  exact congrArg (fun k => E1 (C k)) huv

#print axioms int_line_surjection_from_int_subgroup_injective
#print axioms actual_CT04_original_W_regular_point_restriction_injective
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualOriginalWRegularPointInjection
