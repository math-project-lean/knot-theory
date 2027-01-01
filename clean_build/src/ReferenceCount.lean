import TopologyCounts
/-! The numerical expression independent of T and of the chosen solution. -/
noncomputable section
namespace Knot036.Numbers
open MeasureTheory
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open EndpointIndexContracts ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P037SameWitness
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10400
set_option maxHeartbeats 1900000
set_option linter.unusedSectionVars false
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : PositiveNormalConvention S) (anchor : Circle)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
variable (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)

def localNumber : ℝ :=
  curvaturePart (x.omega : ℝ)
    (∫ y, P044NativeKad.k_ad x d n S hS hAb pos anchor hn w.Q hR y ∂w.Q.mu)
    (P044CompactIntegral.C x d n S hS hAb) (positiveDoublePointCount d.disk)

theorem reference_eq_local (T : TopologyData d.disk) (ht : T.Conditions)
    (a : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    PhysicalIndexBalance.referenceBulk x d n S hS T a =
      localNumber x d n hn S hS hAb pos anchor w hR := by
  have h := PhysicalIndexBalance.closed_eq_referenceBulk_add x d n hn S hS hAb pos anchor w hR T a 0
  rw [closed_count T ht] at h
  unfold localNumber
  exact (add_right_cancel (sub_left_inj.mp h)).symm

theorem test_local (r : ℤ) :
    (∀ T : TopologyData d.disk, T.Conditions →
      ∀ a : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S,
        (r : ℝ) - PhysicalIndexBalance.referenceBulk x d n S hS T a = 1) ↔
    (Nonempty (KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) →
      (r : ℝ) = localNumber x d n hn S hS hAb pos anchor w hR + 1) := by
  constructor
  · rintro h ⟨a⟩
    obtain ⟨T,ht⟩ := topology_exists d.disk
    have h₁ := h T ht a
    rw [reference_eq_local x d n hn S hS hAb pos anchor w hR T ht a] at h₁
    exact (sub_eq_iff_eq_add'.mp h₁)
  · intro h T ht a
    rw [reference_eq_local x d n hn S hS hAb pos anchor w hR T ht a, h ⟨a⟩,add_sub_cancel_left]

#print axioms localNumber
#print axioms reference_eq_local
#print axioms test_local
end Knot036.Numbers
end
