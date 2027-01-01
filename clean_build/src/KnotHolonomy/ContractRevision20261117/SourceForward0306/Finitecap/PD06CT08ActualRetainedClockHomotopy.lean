import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08FullOriginalSourceRetained
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open SourceEndpointContracts SourceActualCapAttachment SourceTruncatedCollarGluing SourceActualTwoCapGluing001
open Geometry.GP02
attribute [local instance] quotientTopology
open scoped unitInterval
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)

def actual_CT08_source_end_circle (side : Bool) : C(Circle,SourceBoundary d.disk) :=
  match side with
  | false => ⟨innerSourceBoundary d.disk, (innerSourceCircle_smooth d.disk).continuous.subtype_mk _⟩
  | true => ⟨outerSourceBoundary d.disk, (outerSourceCircle_smooth d.disk).continuous.subtype_mk _⟩

def actual_CT08_retained_clock_time (t : capAttachmentTimeOpen x d) (u : unitInterval) : EndTime :=
  ⟨u.val * (2 + t.val),mul_nonneg u.property.1 (capAttachmentShift x d t).property.le⟩

theorem actual_CT08_retained_clock_time_zero (t : capAttachmentTimeOpen x d) :
    actual_CT08_retained_clock_time x d t 0 = endTimeZero :=
  Subtype.ext (zero_mul _)

theorem actual_CT08_retained_clock_time_one (t : capAttachmentTimeOpen x d) :
    actual_CT08_retained_clock_time x d t 1 = positiveTimeToEndTime (capAttachmentShift x d t) :=
  Subtype.ext (one_mul _)

private theorem ct08_surface_end_continuous :
    Continuous (surfaceEnd d.disk) := by
  change Continuous (endMap (SourceBoundary d.disk))
  exact continuous_quot_mk.comp continuous_inr

/-- The literal continuous original completion cylinder remains wholly on
the retained side from its true intrinsic endpoint to the adopted cap
clock. Its original parameter θ is untouched by this transport. -/
def actual_CT08_retained_clock_homotopy (side : Bool) (t : capAttachmentTimeOpen x d) :
    C(unitInterval × Circle,originalSurfacePortion x d G) := by
  let H := fun p : unitInterval × Circle =>
    surfaceEnd d.disk (actual_CT08_source_end_circle x d side p.2,actual_CT08_retained_clock_time x d t p.1)
  have hc : Continuous (actual_CT08_retained_clock_time x d t) :=
    (continuous_subtype_val.mul continuous_const).subtype_mk _
  have hH : Continuous H := (ct08_surface_end_continuous x d).comp
    (((actual_CT08_source_end_circle x d side).continuous.comp continuous_snd).prodMk
      (hc.comp continuous_fst))
  have inside (p : unitInterval × Circle) : H p ∈ originalSurfacePortion x d G := by
    change p.1.val * (2 + t.val) < (1 + capAttachmentWidth x d) + 1
    refine (mul_le_of_le_one_left (capAttachmentShift x d t).property.le p.1.property.2).trans_lt ?_
    linarith [t.property.2]
  exact ⟨fun p => ⟨H p,inside p⟩,hH.subtype_mk inside⟩

theorem actual_CT08_retained_clock_starts_at_intrinsic_end (side : Bool) (t : capAttachmentTimeOpen x d)
    (θ : Circle) :
    ((actual_CT08_retained_clock_homotopy x d G side t) (0,θ)).val =
      surfaceCore d.disk (actual_CT08_source_end_circle x d side θ).val := by
  change surfaceEnd d.disk (actual_CT08_source_end_circle x d side θ,
    actual_CT08_retained_clock_time x d t 0) = _
  rw [actual_CT08_retained_clock_time_zero]
  exact (core_eq_end_zero (SourceBoundary d.disk) _).symm

theorem actual_CT08_retained_clock_ends_at_cap_time (side : Bool) (t : capAttachmentTimeOpen x d)
    (θ : Circle) :
    ((actual_CT08_retained_clock_homotopy x d G side t) (1,θ)).val =
      actualOpenSurfaceEnd d.disk side (θ,capAttachmentShift x d t) := by
  change surfaceEnd d.disk (actual_CT08_source_end_circle x d side θ,
    actual_CT08_retained_clock_time x d t 1) = _
  rw [actual_CT08_retained_clock_time_one]
  cases side <;> rfl

#print axioms actual_CT08_retained_clock_homotopy
#print axioms actual_CT08_retained_clock_starts_at_intrinsic_end
#print axioms actual_CT08_retained_clock_ends_at_cap_time
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
