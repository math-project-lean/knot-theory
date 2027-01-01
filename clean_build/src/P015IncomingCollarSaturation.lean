import P015IncomingProductSmooth

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Filter Topology Manifold Metric
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceUnknotNormalCoordinates
open SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingAttachmentSmooth001 SourceActualIncomingBallNative001
open GG01

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

/-- The actual full native collar, cut only by the retained raw attachment time. -/
def incomingNativeCollarSet (γ : ℝ) : Set incomingCapBall :=
  incomingAttachmentCapPoint x d '' {p : IncomingNativeProduct x d | p.2.val < γ}

theorem incomingProductCap_norm (p : IncomingNativeProduct x d) :
    ‖(incomingAttachmentCapPoint x d p).val‖ = incomingProductRadius x d p.2 := by
  rw [incomingProductCap_value,norm_smul,
    Real.norm_of_nonneg (incomingProductRadius_pos x d p.2).le,
    mem_sphere_zero_iff_norm.mp p.1.property,mul_one]

theorem incomingProductCap_rawTime (p : IncomingNativeProduct x d) :
    2 * capAttachmentWidth x d * (1-‖(incomingAttachmentCapPoint x d p).val‖) =
      p.2.val := by
  rw [incomingProductCap_norm,incomingProductRadius]
  field_simp [(capAttachmentWidth_pos x d).ne']
  <;> ring

theorem incomingNativeCollarSet_iff (γ : ℝ) (z : incomingCapBall) :
    z ∈ incomingNativeCollarSet x d γ ↔
      (1/2 : ℝ) < ‖z.val‖ ∧ ‖z.val‖ < 1 ∧
        2 * capAttachmentWidth x d * (1-‖z.val‖) < γ := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    refine ⟨?_,?_,?_⟩
    · rw [incomingProductCap_norm]
      exact (incomingProductRadius_bounds x d p.2).1
    · rw [incomingProductCap_norm]
      exact (incomingProductRadius_bounds x d p.2).2
    · rwa [incomingProductCap_rawTime]
  · rintro ⟨hlo,hhi,ht⟩
    let v : incomingAnnulus := ⟨z.val,by
      change dist z.val 0 ∈ Ioo (1/2 : ℝ) 1
      simpa only [dist_zero_right,mem_Ioo] using And.intro hlo hhi⟩
    refine ⟨incomingAnnulusToProduct x d v,ht,?_⟩
    apply Subtype.ext
    exact incomingAnnulusToProduct_cap x d v

/-- The original branched native projection preserves the full raw collar set. -/
theorem incomingNativeCollarSet_projection_iff (n : ℕ) (γ : ℝ) (z : incomingCapBall) :
    incomingNativeBallMap n z ∈ incomingNativeCollarSet x d γ ↔
      z ∈ incomingNativeCollarSet x d γ := by
  rw [incomingNativeCollarSet_iff,incomingNativeCollarSet_iff]
  change ((1/2 : ℝ) < ‖incomingNativeCover n z.val‖ ∧
      ‖incomingNativeCover n z.val‖ < 1 ∧
      2 * capAttachmentWidth x d * (1-‖incomingNativeCover n z.val‖) < γ) ↔ _
  rw [incomingNativeCover_norm]

theorem incomingNativeCollarSet_preimage (n : ℕ) (γ : ℝ) :
    incomingNativeBallMap n ⁻¹' incomingNativeCollarSet x d γ =
      incomingNativeCollarSet x d γ := by
  ext z
  exact incomingNativeCollarSet_projection_iff x d n γ z

/-- Exact subtype-valued commuting square for the actual radial cap graph. -/
theorem incomingProductCap_projection_eq (n : ℕ) (p : IncomingNativeProduct x d) :
    incomingAttachmentCapPoint x d (incomingNativeSphereMap n p.1,p.2) =
      incomingNativeBallMap n (incomingAttachmentCapPoint x d p) := by
  apply Subtype.ext
  exact (incomingProductCap_projection x d n p).symm

#print axioms incomingNativeCollarSet_projection_iff
#print axioms incomingProductCap_projection_eq

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41
