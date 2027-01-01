import KnotHolonomy.ContractRevision20261110.SourceActualIncomingRootBallPhysical001
import KnotHolonomy.ContractRevision20261110.SourceActualIncomingCoverDerivative001

/-!
Actual incoming physical sheets exist at every punctured root-ball point.
The fixed C_n local inverse and the original incoming overlap's injectivity
supply them. The planar-divisor exclusion is proved using the SAME radial
attachment and actual native boundary point. No local injectivity supplier
is appended to the original assumptions.
DRAFT_UNCOMPILED: same-source build and exact-owner audit pending.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261110.SourceActualIncomingRootBallSheets001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualIncomingAttachment001 SourceActualIncomingBallNative001
open SourceActualIncomingRootCollar001 SourceActualIncomingRootMetricMatch001
open SourceActualIncomingRootBallPhysical001 SourceActualIncomingCoverDerivative001

local instance : Fact (Module.finrank ℝ KnotHolonomy.Dots.SharedGeometry.E4 = 3 + 1) := ⟨by simp [KnotHolonomy.Dots.SharedGeometry.E4]⟩

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (s₀ : Circle)
  (n : ℕ) (hn : 0 < n)

theorem incomingMetricRootPoint_not_divisor (q : IncomingRootMetricPuncturedSource x d s₀) :
    (incomingMetricRootPoint x d s₀ n hn q).val ∉ incomingCapDivisor := by
  intro h
  have hp := (incomingNativeBallMap_divisor_iff n
    (incomingMetricRootPoint x d s₀ n hn q).val).mpr h
  rw [incomingMetricRootPoint_projection] at hp
  let b := nativeTubeCoveredParam unknotRepresentative n (incomingMetricToCovered x d s₀ q).1
  change incomingCapPoint (capAttachmentWidth x d) (capAttachmentWidth_pos x d)
    (b.val, q.2) ∈ incomingCapDivisor at hp
  exact b.property ((incomingCapPoint_divisor_iff _ _ (b.val, q.2)).mp hp)

theorem incomingMetricBall_not_divisor (y : incomingMetricBallOpen x d s₀ n hn) :
    y.val.val ∉ incomingCapDivisor := by
  have h := incomingMetricRootPoint_not_divisor x d s₀ n hn
    (incomingMetricBallInverse x d s₀ n hn y)
  rw [incomingMetricBallInverse_rootPoint] at h
  exact h

def incomingMetricBallValue (y : incomingMetricBallOpen x d s₀ n hn) : KnotHolonomy.Dots.SharedGeometry.E4 := y.val.val.val

theorem incomingMetricBallValue_continuous : Continuous (incomingMetricBallValue x d s₀ n hn) :=
  continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)

theorem incomingMetricBallValue_injective : Injective (incomingMetricBallValue x d s₀ n hn) := by
  intro y z h
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  exact h

theorem incomingMetricBallValue_normal_ne_zero (y : incomingMetricBallOpen x d s₀ n hn) :
    incomingNormalCoordinate (incomingMetricBallValue x d s₀ n hn y) ≠ 0 := by
  intro h
  exact incomingMetricBall_not_divisor x d s₀ n hn y
    ((incomingNormalCoordinate_zero_iff _).mp h)

variable {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw d.disk nu omega) (hnu : 0 < nu)

theorem incomingMetricBallPhysical_eq_implies_cover_eq
    (y z : incomingMetricBallOpen x d s₀ nu hnu)
    (h : incomingMetricBallPhysical x d s₀ S hnu y = incomingMetricBallPhysical x d s₀ S hnu z) :
    incomingNativeCover nu (incomingMetricBallValue x d s₀ nu hnu y) =
      incomingNativeCover nu (incomingMetricBallValue x d s₀ nu hnu z) := by
  have hy := incomingMetricBallPhysical_readback x d s₀ S hnu y
  have hz := incomingMetricBallPhysical_readback x d s₀ S hnu z
  have he : actualIncomingOverlap x d S.completion (incomingNativeBallMap nu y.val.val) =
      actualIncomingOverlap x d S.completion (incomingNativeBallMap nu z.val.val) :=
    Subtype.ext (hy.2.symm.trans ((congrArg Subtype.val h).trans hz.2))
  have hb := (actualIncomingOverlap x d S.completion).injOn hy.1 hz.1 he
  exact congrArg Subtype.val hb

theorem exists_incomingMetricBallPhysical_injective_neighborhood
    (p : incomingMetricBallOpen x d s₀ nu hnu) :
    ∃ U : TopologicalSpace.Opens (incomingMetricBallOpen x d s₀ nu hnu), p ∈ U ∧
      InjOn (incomingMetricBallPhysical x d s₀ S hnu) U := by
  let V := incomingMetricBallValue x d s₀ nu hnu
  obtain ⟨e, he, hp, _, _, _⟩ := incomingNativeCover_exists_localInverse nu hnu (V p)
    (incomingMetricBallValue_normal_ne_zero x d s₀ nu hnu p)
  let U : TopologicalSpace.Opens (incomingMetricBallOpen x d s₀ nu hnu) :=
    ⟨V ⁻¹' e.source, e.open_source.preimage (incomingMetricBallValue_continuous x d s₀ nu hnu)⟩
  refine ⟨U, hp, ?_⟩
  intro y hy z hz hyz
  apply incomingMetricBallValue_injective x d s₀ nu hnu
  apply e.injOn hy hz
  exact (he (V y)).trans ((incomingMetricBallPhysical_eq_implies_cover_eq x d s₀ S hnu y z hyz).trans
    (he (V z)).symm)

#print axioms incomingMetricBall_not_divisor
#print axioms incomingMetricBallPhysical_eq_implies_cover_eq
#print axioms exists_incomingMetricBallPhysical_injective_neighborhood
end KnotHolonomy.ContractRevision20261110.SourceActualIncomingRootBallSheets001
