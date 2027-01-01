import GG39bNativeCapScalarTransfer

/-! Full-axis native scalar transfer on the actual original outgoing cap.
The original normalized sign gauge is retained and the genuine cap-chart
partial diffeomorphism supplies its inverse, at both regular and axis points. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 2200000
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bNativeCapScalar
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG02.Outgoing809
open Geometry.GG02.OriginalWeight809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry1002
open GG39bOriginalNativeLaws
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

def outgoingProjection (q : actual962FullPiece x d n) : ActualTwoCapAttachment x d S.completion :=
  Geometry.GP942.Rescue809.outgoingInclusion x d S.completion ⟨(capBranchedProjection x d n q.val).val,q.property⟩

theorem outgoing_raw_center_mem (q : actual962FullPiece x d n) :
    (actual962Chart x d n hn q).symm q.val∈(actual966ChartAt x d n S hn q).domain := by
  have ht := actual962_center_target x d n hn q
  have hs := (actual962Chart x d n hn q).map_target ht
  have hi := (actual962Chart x d n hn q).right_inv ht
  rcases q with ⟨q,hq⟩
  cases q with
  | inl e =>
    refine ⟨hs,?_⟩
    change (actual962Chart x d n hn ⟨.inl e,hq⟩)
      ((actual962Chart x d n hn ⟨.inl e,hq⟩).symm (.inl e))∈
        (actual962FullPiece x d n : Set _)∩actual966Sheet x d n e
    rw [hi]
    refine ⟨hq,?_⟩
    unfold actual966Sheet
    exact ⟨e,by simp,rfl⟩
  | inr a =>
    refine ⟨hs,?_⟩
    change (actual962Chart x d n hn ⟨.inr a,hq⟩)
      ((actual962Chart x d n hn ⟨.inr a,hq⟩).symm (.inr a))∈
        actual962AxisWindow x d n hn ⟨.inr a,hq⟩
    rw [hi]
    exact (actual962_window_data x d n hn ⟨.inr a,hq⟩ rfl).2.1

theorem outgoing_raw_center_projection (q r : actual962FullPiece x d n)
    (hr : r.val∈(actual962Chart x d n hn q).target) :
    (actual966ChartAt x d n S hn q).projection ((actual962Chart x d n hn q).symm r.val)=
      outgoingProjection x d n S r := by
  rw [actual950_family_projection]
  change Geometry.GP942.Rescue809.outgoingInclusion x d S.completion
    (actual962PiecePoint x d n q ((actual962Chart x d n hn q) ((actual962Chart x d n hn q).symm r.val)))=_
  rw [(actual962Chart x d n hn q).right_inv hr]
  exact congrArg _ (Subtype.ext (actual962_piece_point_val x d n q r.property))

def outgoingGauge (q : actual962FullPiece x d n) : E4≃L[ℝ]E4 :=
  retained950NativeGauge (actual950OutgoingWeight x d n hn q (outgoing809SignData x d n S hn q).center)

theorem outgoing_normalized_center_mem (q : actual962FullPiece x d n) :
    outgoingGauge x d n S hn q ((actual962Chart x d n hn q).symm q.val)∈
      (outgoing809NormalizedChart x d n S hn q).domain := by
  let D := outgoing809SignData x d n S hn q
  let g := outgoingGauge x d n S hn q
  change g.symm (g ((actual962Chart x d n hn q).symm q.val))∈(actual966ChartAt x d n S hn q).domain ∧
    (actual966ChartAt x d n S hn q).projection (g.symm (g ((actual962Chart x d n hn q).symm q.val)))∈D.base
  rw [g.symm_apply_apply]
  refine ⟨outgoing_raw_center_mem x d n S hn q,?_⟩
  rw [outgoing_raw_center_projection x d n S hn q q (actual962_center_target x d n hn q)]
  change outgoingProjection x d n S q∈D.base
  rw [show outgoingProjection x d n S q=(actual966ChartAt x d n S hn q).projection D.center from D.hit.symm]
  exact D.center_base

variable (f : ActualTwoCapAttachment x d S.completion→ℝ)
  (hf : (GC10Primitive1085.calculus (actual1085Atlas x d n S hn B.D)).regular f)

include hf in
theorem outgoing_smooth : letI := capFilledChartedSpace x d n hn
    ContMDiff (modelWithCornersEuclideanHalfSpace 4) 𝓘(ℝ) ∞ (f ∘ outgoingProjection x d n S) := by
  letI := capFilledChartedSpace x d n hn
  intro q
  let j := actual962Chart x d n hn q
  let e := Repair809.outgoing870InverseChartPartial x d n hn (actual962Interior x d n hn q)
  let g := outgoingGauge x d n S hn q
  let C := outgoing809NormalizedChart x d n S hn q
  let H : actual962FullPiece x d n→E4 := fun r=>g (j.symm r.val)
  have ht : q.val∈j.target := actual962_center_target x d n hn q
  have hg : ContMDiff 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ g := g.contDiff.contMDiff
  have hH : ContMDiffAt (modelWithCornersEuclideanHalfSpace 4) 𝓘(ℝ,E4) ∞ H q :=
    (hg.contMDiffAt.comp q
      ((e.contMDiffOn_invFun.contMDiffAt (e.open_target.mem_nhds ht)).comp q
        (contMDiff_subtype_val (U := actual962FullPiece x d n)).contMDiffAt))
  have hm : H q∈C.domain := outgoing_normalized_center_mem x d n S hn q
  have hc := all_native_smooth x d n S hn anchor B f hf (.inl q)
  change ContDiffOn ℝ ∞ (f ∘ C.projection) C.domain at hc
  have hsm := (hc.contDiffAt (C.domain_open.mem_nhds hm)).contMDiffAt.comp q hH
  have he : ((f ∘ C.projection) ∘ H)=ᶠ[𝓝 q](f ∘ outgoingProjection x d n S) := by
    filter_upwards [(continuous_subtype_val.continuousAt : ContinuousAt
      (Subtype.val : actual962FullPiece x d n→CapFilledCarrier x d n) q).preimage_mem_nhds
        (j.open_target.mem_nhds ht)] with r hr
    apply congrArg f
    change (actual966ChartAt x d n S hn q).projection (g.symm (g (j.symm r.val)))=_
    rw [g.symm_apply_apply]
    exact outgoing_raw_center_projection x d n S hn q r hr
  exact hsm.congr_of_eventuallyEq he.symm

#print axioms outgoing_raw_center_mem
#print axioms outgoing_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bNativeCapScalar
