import KnotHolonomy.ContractRevision20261021.SobolevOrderRestriction
import KnotHolonomy.ContractRevision20261021.FaithfulCompletion

/-! SOURCE ONLY. The already constructed literal restriction of the
SAME finite jet array is a bounded linear map on the SAME actual closed
submodules. Its physical representative and weight are unchanged. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261021.SobolevOrderRestrictionLinearMap
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open SobolevOrderRestriction FaithfulCompletion

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

theorem sobolevOrderRestriction_norm_bound (p low high : ℕ) (h : low ≤ high)
    (u : OriginalTensorSobolevModule S p high) :
    ‖(sobolevOrderRestriction S p low high h u).val‖ ≤ (low+1 : ℝ) * ‖u‖ := by
  change ‖(sobolevOrderRestriction S p low high h u).val‖ ≤ (low+1 : ℝ) * ‖u.val‖
  have hc : (low+1 : ℝ≥0∞) ≠ ⊤ := by simp
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top hc enorm_ne_top)
    (sobolevOrderRestriction_enorm_bound S p low high h u)
  have hcr : (low+1 : ℝ≥0∞).toReal = (low+1 : ℝ) := by
    simpa only [Nat.cast_add,Nat.cast_one] using ENNReal.toReal_natCast (low+1)
  simpa only [ENNReal.toReal_mul,hcr,toReal_enorm] using hr

def sobolevOrderRestrictionLinearMap (p low high : ℕ) (h : low ≤ high) :
    OriginalTensorSobolevModule S p high →L[ℝ] OriginalTensorSobolevModule S p low :=
  LinearMap.mkContinuous
    { toFun := sobolevOrderRestriction S p low high h
      map_add' := by
        intro u v
        apply Subtype.ext
        apply PiLp.ext
        intro j
        rfl
      map_smul' := by
        intro c u
        apply Subtype.ext
        apply PiLp.ext
        intro j
        rfl }
    (low+1 : ℝ) (sobolevOrderRestriction_norm_bound S p low high h)

theorem sobolevOrderRestrictionLinearMap_apply (p low high : ℕ) (h : low ≤ high)
    (u : OriginalTensorSobolevModule S p high) :
    sobolevOrderRestrictionLinearMap S p low high h u =
      sobolevOrderRestriction S p low high h u := rfl

theorem sobolevOrderRestrictionLinearMap_physical_iff (p low high : ℕ) (h : low ≤ high)
    (u : OriginalTensorSobolevModule S p high)
    (phi : ASDGeometry.Complement S.completion → ℝ)
    (a : ASDAdjoint.CovariantTensor S.bundle p) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p low phi
      (sobolevOrderRestrictionLinearMap S p low high h u) a ↔
    KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p high phi u a :=
  sobolevOrderRestriction_physical_iff S p low high h u phi a

#print axioms sobolevOrderRestriction_norm_bound
#print axioms sobolevOrderRestrictionLinearMap
#print axioms sobolevOrderRestrictionLinearMap_apply
#print axioms sobolevOrderRestrictionLinearMap_physical_iff
end KnotHolonomy.ContractRevision20261021.SobolevOrderRestrictionLinearMap
