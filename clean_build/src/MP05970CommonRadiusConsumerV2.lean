import MP05970ActualBaseHalfStripsV2
import MP05970SeparatedActualBodiesV2
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05970
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapNormalCharts
open SourceCapAngularNormalBox SourceCapAngularMembrane SourceActualCapSlitSheets
open SourceActualCurtainRibbonInjectivity
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
theorem actual_offset_bound (neg : Bool) (a : ℝ) (ha : 0<a)
    (haw : a≤capAngularBoxWidth x d) : ‖signedOffset neg a‖≤curtainRibbonWidth x d := by
  rw [offset_norm neg a ha]
  exact haw.trans (capAngularBoxWidth_ribbon x d)
theorem actual_offset_radii_distinct (neg₁ neg₂ : Bool) (a : ℝ) (ha : 0<a) :
    signedOffset neg₁ a ≠ signedOffset neg₂ (2*a) := by
  intro he
  have h := congrArg norm he
  rw [offset_norm neg₁ a ha, offset_norm neg₂ (2*a) (mul_pos (by norm_num) ha)] at h
  linarith
/-- Same a and 2a as the actual base half-strips, retaining every original sheet label. -/
theorem same_radius_actual_annulus_exclusion (a : ℝ) (ha : 0<a)
    (haw : a≤capAngularBoxWidth x d) (h2a : 0<2*a) (h2aw : 2*a≤capAngularBoxWidth x d)
    (neg₁ neg₂ : Bool) (n : ℕ) (e f : CapSlitCoverFiber x d n)
    (p q : CapSurface x) (t s : unitInterval) :
    angularSheet x d (signedOffset neg₁ a) (actual_offset_bound x d neg₁ a ha haw)
      (offset_ne_zero neg₁ a ha) n e (p,angularAnnulusRadius x d (p,t)) ≠
    angularSheet x d (signedOffset neg₂ (2*a)) (actual_offset_bound x d neg₂ (2*a) h2a h2aw)
      (offset_ne_zero neg₂ (2*a) h2a) n f (q,s) := by
  exact angularAnnulusSheet_ne_other_cone x d _ _ _ n e _ _ _
    (actual_offset_radii_distinct neg₁ neg₂ a ha) f p q t s
#print axioms same_radius_actual_annulus_exclusion
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05970
