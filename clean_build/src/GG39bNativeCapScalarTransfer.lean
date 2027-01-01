import GG39bOriginalNativeChartLaws

/-! Genuine scalar transfer from the unchanged original native chart packet
onto the actual cap native manifolds. Branched coarse projections are never
assumed smooth; the scalar's actual native coordinate functions are used. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1800000
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bNativeCapScalar
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingAttachmentSmooth001 SourceActualIncomingBallNative001
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG02.Outgoing809
open Geometry.GG02.OriginalWeight809 Geometry.GG02.Reentry983
open GG39bOriginalNativeLaws
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

def incomingProjection (p : incomingCapBall) : ActualTwoCapAttachment x d S.completion :=
  Geometry.GP942.Rescue809.incomingInclusion x d S.completion (incomingNativeBallMap n p)

variable (f : ActualTwoCapAttachment x d S.completion→ℝ)
  (hf : (GC10Primitive1085.calculus (actual1085Atlas x d n S hn B.D)).regular f)

include hf in
theorem incoming_smooth : ContMDiff 𝓘(ℝ,E4) 𝓘(ℝ) ∞ (f ∘ incomingProjection x d n S) := by
  intro p
  let j := incoming863InverseChart p
  have hp : p.val∈j.source := (incoming863_chart_geometry p).2.2.1
  have hc := all_native_smooth x d n S hn anchor B f hf (.inr (.inl p))
  change ContDiffOn ℝ ∞ (f ∘ Incoming809.incoming949Projection x d n S p) j.source at hc
  have hc' := (hc.contDiffAt (j.open_source.mem_nhds hp)).contMDiffAt.comp p
    (contMDiff_subtype_val (U := incomingCapBall)).contMDiffAt
  have he : (fun q : incomingCapBall => f (Incoming809.incoming949Projection x d n S p q.val))=
      f ∘ incomingProjection x d n S := by
    funext q
    have hq : j q.val=q := by
      apply Subtype.ext
      exact (Incoming809.incoming949_chart_exact p).2.2 q.val (by
        rw [(Incoming809.incoming949_chart_exact p).1]
        exact q.property)
    change f (Geometry.GP942.Rescue809.incomingInclusion x d S.completion (incomingNativeBallMap n (j q.val)))=_
    rw [hq]
    rfl
  exact he ▸ hc'

def incomingCollarProjection (p : UnitS3×capAttachmentTimeOpen x d) :
    ActualTwoCapAttachment x d S.completion :=
  incomingProjection x d n S (incomingAttachmentCapPoint x d p)

include hf in
theorem incoming_collar_smooth : ContMDiff ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
    (f ∘ incomingCollarProjection x d n S) :=
  (incoming_smooth x d n S hn anchor B f hf).comp (incomingAttachmentCapPoint_smooth x d)

#print axioms incoming_smooth
#print axioms incoming_collar_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bNativeCapScalar
