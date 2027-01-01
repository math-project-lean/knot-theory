import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08RetainedActualSourceRetraction
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08OriginalEndpointCycles
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261026 NativeActualSourceAnnulus NativeActualSourceInteriorAnnulus
open PD06
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def ct08IntrinsicEndSet (side : Bool) : Set (OriginalAnnulusIntrinsicBoundary d.disk) :=
  if side then originalAnnulusBoundaryOneEnd d.disk else originalAnnulusBoundaryZeroEnd d.disk

def ct08IntrinsicEndTime (side : Bool) : ClosedAnnulusTime :=
  if side then closedAnnulusTimeOne else closedAnnulusTimeZero

/-- The original physical angular parameter is literally the SAME parameter
in the native source annulus, at each END. This is not equality merely of
ranges or degrees. It follows from the original interpolated radius. -/
theorem ct08_original_source_angle_exact_slice (side : Bool) (θ : Circle) :
    (actual_CT08_source_end_circle x d side θ).val =
      (actualSourceAnnulusHomeomorph d.disk).symm (θ, ct08IntrinsicEndTime side) := by
  cases side
  · apply Subtype.ext
    change innerSource (punctureGeometry d.disk).center (punctureGeometry d.disk).radius θ =
      actualSourceAnnulusPoint d.disk θ 0
    simp [actualSourceAnnulusPoint,actualSourceAnnulusRadius,innerSource]
  · apply Subtype.ext
    change KnotHolonomy.Dots.SharedGeometry.circlePoint θ = actualSourceAnnulusPoint d.disk θ 1
    simp [actualSourceAnnulusPoint,actualSourceAnnulusRadius]

private theorem ct08_source_angle_hits_end (side : Bool) (θ : Circle) :
    actual_CT08_source_end_circle x d side θ ∈ ct08IntrinsicEndSet x d side := by
  have e : actualSourceAnnulusHomeomorph d.disk (actual_CT08_source_end_circle x d side θ).val =
      (θ,ct08IntrinsicEndTime side) := by
    rw [ct08_original_source_angle_exact_slice,Homeomorph.apply_symm_apply]
  cases side
  · change ((actualSourceAnnulusHomeomorph d.disk (actual_CT08_source_end_circle x d false θ).val).2).val < 1/2
    rw [e]
    norm_num [ct08IntrinsicEndTime,closedAnnulusTimeZero]
  · change 1/2 < ((actualSourceAnnulusHomeomorph d.disk (actual_CT08_source_end_circle x d true θ).val).2).val
    rw [e]
    norm_num [ct08IntrinsicEndTime,closedAnnulusTimeOne]

private theorem ct08_intrinsic_point_has_end_time (side : Bool) (p : ct08IntrinsicEndSet x d side) :
    (actualSourceAnnulusHomeomorph d.disk p.val.val).2 = ct08IntrinsicEndTime side := by
  apply Subtype.ext
  rcases originalAnnulusBoundaryClock_endpoints d.disk p.val with h|h <;>
    cases side
  · exact h
  · have z := p.property
    change 1/2 < originalAnnulusBoundaryClock d.disk p.val at z
    linarith
  · have z := p.property
    change originalAnnulusBoundaryClock d.disk p.val < 1/2 at z
    linarith
  · exact h

/-- Each actual native original intrinsic end is parameterized by its own
physical circle with this exact homeomorphism. -/
def ct08_original_angular_end_homeo (side : Bool) : Circle ≃ₜ ct08IntrinsicEndSet x d side := by
  let E := actualSourceAnnulusHomeomorph d.disk
  let f : Circle → ct08IntrinsicEndSet x d side := fun θ => ⟨actual_CT08_source_end_circle x d side θ,ct08_source_angle_hits_end x d side θ⟩
  let g := fun p : ct08IntrinsicEndSet x d side => (E p.val.val).1
  have left : LeftInverse g f := by
    intro θ
    change (E (actual_CT08_source_end_circle x d side θ).val).1 = θ
    rw [ct08_original_source_angle_exact_slice,Homeomorph.apply_symm_apply]
  have right : RightInverse g f := by
    intro p
    apply Subtype.ext
    apply Subtype.ext
    change (actual_CT08_source_end_circle x d side (g p)).val = p.val.val
    rw [ct08_original_source_angle_exact_slice]
    apply E.injective
    rw [Homeomorph.apply_symm_apply]
    exact Prod.ext rfl (ct08_intrinsic_point_has_end_time x d side p).symm
  exact ⟨⟨f,g,left,right⟩, (actual_CT08_source_end_circle x d side).continuous.subtype_mk _,
    continuous_fst.comp (E.continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val))⟩

#print axioms ct08_original_source_angle_exact_slice
#print axioms ct08_original_angular_end_homeo
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
