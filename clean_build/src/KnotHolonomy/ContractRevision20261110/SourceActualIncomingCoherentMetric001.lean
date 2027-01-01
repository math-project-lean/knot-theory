import KnotHolonomy.ContractRevision20261110.SourceActualIncomingMetricRootTransport001
import KnotHolonomy.ContractRevision20261109.SourceOpenMetricSmooth

/-!
Full-axis coherence of the actual incoming root windows. Equality away
from the fixed divisor is the proved original physical pullback equality;
it extends across the divisor by density on the actual tangent bundle.
The resulting collar tensor is positive and smooth on the complete SAME
radial collar. Values outside that collar are only a harmless totalization.

NEW_UNBUILT: same-source kernel build and recursive owner audit pending.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
open Set Function Filter Topology Manifold Bundle
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261110.SourceActualIncomingCoherentMetric001
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261109.SourceOpenMetricEquality
open KnotHolonomy.ContractRevision20261109.SourceOpenMetricSmooth
open SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingAttachmentSmooth001
open SourceActualIncomingRootCollar001 SourceActualIncomingMetricWindows001
open SourceActualIncomingOriginalMeasure001 SourceActualIncomingMetricPhysical001
open SourceActualIncomingMetricRootTransport001

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw d.disk nu omega)
  (hS : S.GeometryConditions) (hnu : 0 < nu)

include hS in
theorem incomingMetricRootTensor_axis_overlap (s t : Circle) (y : incomingCapBall)
    (hs : y ∈ incomingRootMetricFullOpen x d nu hnu s)
    (ht : y ∈ incomingRootMetricFullOpen x d nu hnu t) :
    incomingMetricRootTensor x d nu hnu s y = incomingMetricRootTensor x d nu hnu t y := by
  let U := incomingRootMetricFullOpen x d nu hnu s ⊓ incomingRootMetricFullOpen x d nu hnu t
  have hA : Continuous (openMetricQuadratic (𝓡 4) U
      (incomingMetricRootTensor x d nu hnu s)) :=
    (open_metric_quadratic_smooth (𝓡 4) (incomingMetricRootTensor x d nu hnu s)
      (incomingRootCollarImage x d nu hnu s)
      (incomingMetricRootTensor_quadratic_smoothOn x d nu hnu s) U
      (fun a => incomingRootMetricFullOpen_subset x d nu hnu s a.property.1)).continuous
  have hB : Continuous (openMetricQuadratic (𝓡 4) U
      (incomingMetricRootTensor x d nu hnu t)) :=
    (open_metric_quadratic_smooth (𝓡 4) (incomingMetricRootTensor x d nu hnu t)
      (incomingRootCollarImage x d nu hnu t)
      (incomingMetricRootTensor_quadratic_smoothOn x d nu hnu t) U
      (fun a => incomingRootMetricFullOpen_subset x d nu hnu t a.property.2)).continuous
  apply open_metric_eq_of_dense (𝓡 4) U
    (incomingMetricRootTensor x d nu hnu s) (incomingMetricRootTensor x d nu hnu t)
    (incomingMetricRootTensor_symmetric x d nu hnu s)
    (incomingMetricRootTensor_symmetric x d nu hnu t) hA hB
    {p : incomingCapBall | p ∉ incomingCapDivisor} incomingOffAxis_dense ?_ y ⟨hs, ht⟩
  intro z hz ho u v
  exact congrArg (fun L => L u v)
    ((incomingMetricRootTensor_physical_on_fullOpen_offAxis x d s S hS hnu z hz.1 ho).trans
      (incomingMetricRootTensor_physical_on_fullOpen_offAxis x d t S hS hnu z hz.2 ho).symm)

/-- None labels the literal physical off-axis window. Some s labels the
qualified root window centered at s, restricted to the original inner radius. -/
def incomingMetricWindow : Option Circle → TopologicalSpace.Opens incomingCapBall
  | none => incomingOriginalMeasureCollarOpen x d
  | some s => incomingRootMetricFullOpen x d nu hnu s

def incomingMetricWindowTensor : Option Circle → ∀ y : incomingCapBall,
    TangentSpace (𝓡 4) y →L[ℝ] TangentSpace (𝓡 4) y →L[ℝ] ℝ
  | none => incomingMetricPhysicalTensor x d S
  | some s => incomingMetricRootTensor x d nu hnu s

theorem incomingMetricWindow_subset_collar (i : Option Circle) :
    incomingMetricWindow x d hnu i ≤ incomingAttachmentCapImage x d := by
  cases i with
  | none => exact fun _ hy => hy.1
  | some s => exact incomingRootMetricFullOpen_subset_collar x d nu hnu s

theorem incomingMetricWindow_cover (y : incomingCapBall)
    (hy : y ∈ incomingAttachmentCapImage x d) :
    ∃ i : Option Circle, y ∈ incomingMetricWindow x d hnu i := by
  classical
  by_cases ho : y ∈ incomingCapDivisor
  · obtain ⟨s, hs⟩ := incomingRootMetricFullOpen_axis_cover x d nu hnu y hy ho
    exact ⟨some s, hs⟩
  · exact ⟨none, hy, ho⟩

include hS in
theorem incomingMetricWindowTensor_agree (i j : Option Circle) (y : incomingCapBall)
    (hi : y ∈ incomingMetricWindow x d hnu i)
    (hj : y ∈ incomingMetricWindow x d hnu j) :
    incomingMetricWindowTensor x d S hnu i y = incomingMetricWindowTensor x d S hnu j y := by
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some t =>
      exact (incomingMetricRootTensor_physical_on_fullOpen_offAxis x d t S hS hnu y hj hi.2).symm
  | some s =>
    cases j with
    | none =>
      exact incomingMetricRootTensor_physical_on_fullOpen_offAxis x d s S hS hnu y hi hj.2
    | some t => exact incomingMetricRootTensor_axis_overlap x d S hS hnu s t y hi hj

theorem incomingMetricWindowTensor_symmetric (i : Option Circle) (y : incomingCapBall)
    (u v : TangentSpace (𝓡 4) y) :
    incomingMetricWindowTensor x d S hnu i y u v =
      incomingMetricWindowTensor x d S hnu i y v u := by
  cases i with
  | none => exact incomingMetricPhysicalTensor_symmetric x d S y u v
  | some s => exact incomingMetricRootTensor_symmetric x d nu hnu s y u v

theorem incomingMetricWindowTensor_positive (i : Option Circle) (y : incomingCapBall)
    (hy : y ∈ incomingMetricWindow x d hnu i) (u : TangentSpace (𝓡 4) y) (hu : u ≠ 0) :
    0 < incomingMetricWindowTensor x d S hnu i y u u := by
  cases i with
  | none => exact incomingMetricPhysicalTensor_positive x d S hnu y hy u hu
  | some s =>
    exact incomingMetricRootTensor_positive x d nu hnu s y
      (incomingRootMetricFullOpen_subset x d nu hnu s hy) u hu

theorem incomingMetricWindowTensor_quadratic_smoothOn (i : Option Circle) :
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 4) incomingCapBall =>
        incomingMetricWindowTensor x d S hnu i z.proj z.2 z.2)
      {z | z.proj ∈ incomingMetricWindow x d hnu i} := by
  cases i with
  | none => exact incomingMetricPhysicalTensor_quadratic_smoothOn x d S hnu
  | some s =>
    exact (incomingMetricRootTensor_quadratic_smoothOn x d nu hnu s).mono
      (fun z hz => incomingRootMetricFullOpen_subset x d nu hnu s hz)

def incomingCollarMetricChoice (y : incomingCapBall)
    (hy : y ∈ incomingAttachmentCapImage x d) : Option Circle :=
  Classical.choose (incomingMetricWindow_cover x d hnu y hy)

theorem incomingCollarMetricChoice_mem (y : incomingCapBall)
    (hy : y ∈ incomingAttachmentCapImage x d) :
    y ∈ incomingMetricWindow x d hnu (incomingCollarMetricChoice x d hnu y hy) :=
  Classical.choose_spec (incomingMetricWindow_cover x d hnu y hy)

def incomingCoherentCollarTensor (y : incomingCapBall) :
    TangentSpace (𝓡 4) y →L[ℝ] TangentSpace (𝓡 4) y →L[ℝ] ℝ := by
  classical
  exact if hy : y ∈ incomingAttachmentCapImage x d then
    incomingMetricWindowTensor x d S hnu (incomingCollarMetricChoice x d hnu y hy) y
    else 0

include hS in
theorem incomingCoherentCollarTensor_on_window (i : Option Circle) (y : incomingCapBall)
    (hy : y ∈ incomingMetricWindow x d hnu i) :
    incomingCoherentCollarTensor x d S hnu y = incomingMetricWindowTensor x d S hnu i y := by
  classical
  have hc := incomingMetricWindow_subset_collar x d hnu i hy
  rw [incomingCoherentCollarTensor, dif_pos hc]
  exact incomingMetricWindowTensor_agree x d S hS hnu _ i y
    (incomingCollarMetricChoice_mem x d hnu y hc) hy

theorem incomingCoherentCollarTensor_symmetric (y : incomingCapBall)
    (u v : TangentSpace (𝓡 4) y) :
    incomingCoherentCollarTensor x d S hnu y u v =
      incomingCoherentCollarTensor x d S hnu y v u := by
  classical
  by_cases hy : y ∈ incomingAttachmentCapImage x d
  · simp only [incomingCoherentCollarTensor, dif_pos hy]
    exact incomingMetricWindowTensor_symmetric x d S hnu _ y u v
  · simp only [incomingCoherentCollarTensor, dif_neg hy, ContinuousLinearMap.zero_apply]

theorem incomingCoherentCollarTensor_positive (y : incomingCapBall)
    (hy : y ∈ incomingAttachmentCapImage x d) (u : TangentSpace (𝓡 4) y) (hu : u ≠ 0) :
    0 < incomingCoherentCollarTensor x d S hnu y u u := by
  classical
  rw [incomingCoherentCollarTensor, dif_pos hy]
  exact incomingMetricWindowTensor_positive x d S hnu _ y
    (incomingCollarMetricChoice_mem x d hnu y hy) u hu

include hS in
theorem incomingCoherentCollarTensor_quadratic_smoothOn :
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 4) incomingCapBall =>
        incomingCoherentCollarTensor x d S hnu z.proj z.2 z.2)
      {z | z.proj ∈ incomingAttachmentCapImage x d} := by
  have hproj : ContMDiff (𝓡 4).tangent (𝓡 4) ∞
      (fun z : TangentBundle (𝓡 4) incomingCapBall => z.proj) := contMDiff_proj _
  intro z hz
  let i := incomingCollarMetricChoice x d hnu z.proj hz
  have hi : z.proj ∈ incomingMetricWindow x d hnu i := incomingCollarMetricChoice_mem x d hnu z.proj hz
  have hN : {w : TangentBundle (𝓡 4) incomingCapBall |
      w.proj ∈ incomingMetricWindow x d hnu i} ∈ 𝓝 z :=
    ((incomingMetricWindow x d hnu i).isOpen.preimage hproj.continuous).mem_nhds hi
  have hA := (incomingMetricWindowTensor_quadratic_smoothOn x d S hnu i z hi).contMDiffAt hN
  apply ContMDiffAt.contMDiffWithinAt
  apply hA.congr_of_eventuallyEq
  filter_upwards [hN] with w hw
  exact congrArg (fun L => L w.2 w.2)
    (incomingCoherentCollarTensor_on_window x d S hS hnu i w.proj hw)

include hS in
theorem incomingCoherentCollarTensor_physical (y : incomingCapBall)
    (hy : y ∈ incomingOriginalMeasureCollarOpen x d) :
    incomingCoherentCollarTensor x d S hnu y = incomingMetricPhysicalTensor x d S y :=
  incomingCoherentCollarTensor_on_window x d S hS hnu none y hy

include hS in
theorem incomingCoherentCollarTensor_root (s : Circle) (y : incomingCapBall)
    (hy : y ∈ incomingRootMetricFullOpen x d nu hnu s) :
    incomingCoherentCollarTensor x d S hnu y = incomingMetricRootTensor x d nu hnu s y :=
  incomingCoherentCollarTensor_on_window x d S hS hnu (some s) y hy

#print axioms incomingMetricRootTensor_axis_overlap
#print axioms incomingCoherentCollarTensor_positive
#print axioms incomingCoherentCollarTensor_quadratic_smoothOn
#print axioms incomingCoherentCollarTensor_physical
#print axioms incomingCoherentCollarTensor_root
end KnotHolonomy.ContractRevision20261110.SourceActualIncomingCoherentMetric001
