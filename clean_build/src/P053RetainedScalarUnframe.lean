import P053RetainedPacketLaws
import GG39bOriginalNativeChartLaws

/-! Undo only the fixed constant gauge in each retained original scalar chart.
The chart, base point and beta region are the unchanged original producers. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053RetainedScalar
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open Geometry.GG02.NormalizedFamily809 Geometry.GG02.OriginalFrame809
open Geometry.GG02.OriginalBeta809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry984
open Geometry.GG06.Rescue809 Registry809
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n) (β : ℝ)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

private theorem undo_constant_gauge (f : E4 → ℝ) (L : E4 ≃L[ℝ] E4) (z : E4)
    (h : ContDiffAt ℝ ∞ (f ∘ L.symm) (L z)) : ContDiffAt ℝ ∞ f z := by
  have hc := h.comp z L.contDiff.contDiffAt
  have he : (f ∘ L.symm) ∘ L = f := by
    funext y
    exact congrArg f (L.symm_apply_apply y)
  exact he ▸ hc

theorem normal_unframe_smooth
    (f : ActualTwoCapAttachment x d S.completion → ℝ)
    (hf : ∀ j : Normalized809Index x d n S,
      ContDiffOn ℝ ∞ (f ∘ (normalized809Family x d n S hn β j).projection)
        (normalized809Family x d n S hn β j).domain)
    (p : Completion.Surface d.disk) (z : retained949Domain x d n S p)
    (hz : (retained949Chart x d n hn S p z).projection z ∈
      actual950RetainedBetaImage x d S.completion β) :
    ContDiffAt ℝ ∞ (f ∘ (retained949Chart x d n hn S p z).projection) z := by
  let C := retained809NormalizedChart x d n S hn β p z
  let L := retained950NativeGauge (retained984Weight x d n S p z)
  have hc : L z ∈ C.domain := (retained809_normalized_center x d n S hn β p z hz).1
  have hs := (hf (.inr (.inr (.inl ⟨p,z⟩)))).contDiffAt (C.domain_open.mem_nhds hc)
  apply undo_constant_gauge _ L z
  exact hs

theorem ordinary_unframe_smooth
    (f : ActualTwoCapAttachment x d S.completion → ℝ)
    (hf : ∀ j : Normalized809Index x d n S,
      ContDiffOn ℝ ∞ (f ∘ (normalized809Family x d n S hn β j).projection)
        (normalized809Family x d n S hn β j).domain)
    (q : capAttachmentOriginalPiece x d S.completion)
    (z : (retained949RegularChart x d n S q).domain)
    (hz : (retained949RegularChart x d n S q).projection z ∈
      actual950RetainedBetaImage x d S.completion β) :
    ContDiffAt ℝ ∞ (f ∘ (retained949RegularChart x d n S q).projection) z := by
  let C := retained809OrdinaryNormalizedChart x d n S β q z
  let L := retained950NativeGauge (retained809OrdinaryWeight x d n S q z)
  have hc : L z ∈ C.domain :=
    (retained809_ordinary_normalized_center x d n S β q z hz).1
  have hs := (hf (.inr (.inr (.inr ⟨q,z⟩)))).contDiffAt (C.domain_open.mem_nhds hc)
  apply undo_constant_gauge _ L z
  exact hs

#print axioms normal_unframe_smooth
#print axioms ordinary_unframe_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053RetainedScalar
