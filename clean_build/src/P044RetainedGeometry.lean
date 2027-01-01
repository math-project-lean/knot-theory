import P037SameOriginalWitness
import P037OriginalSourceBandOpen

/-!
P044 geometric component on the single original paired witness.  These
statements identify the actual retained region and omitted original tails.
The per-a ambient and compensated-axis curvature statements are separate
PH04/PH05 obligations; this module does not assume or assert them.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open Set
open scoped Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P044Retained
open P037SameWitness P037BandPoints P037FullOriginalBand GG39bOriginalEnds
open P037OriginalSourceBands
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualTwoCapShrunkCover
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

variable (w : Paired x d n S hn anchor)

theorem beta_positive : 0 < w.Q.beta :=
  P030GG42.gamma_positive x d n S hn anchor w.Q

theorem same_gamma_positive : 0 < w.B.gamma := by
  rw [← w.beta_eq]
  exact beta_positive x d n hn S anchor w

/-- The literal retained mask, viewed in the original physical ambient
carrier through its actual original-piece inclusion. -/
def retainedAmbient : Set (Completion.Ambient d.disk) :=
  {q | ∃ r : capAttachmentOriginalPiece x d S.completion,
    r.val = q ∧ r ∈ retainedOriginalOpen x d S.completion w.Q.beta}

/-- All original time <= 2 is retained.  This statement includes both
ends and the original axis; no off-axis restriction is introduced. -/
theorem original_core_retained (q : Completion.Ambient d.disk)
    (hq : actualAttachedTime d.disk q ≤ 2) :
    q ∈ retainedAmbient x d n hn S anchor w := by
  have hb := beta_positive x d n hn S anchor w
  have hw := P030GG42.gamma_lt_attachment x d n S hn anchor w.Q
  have hwidth : 0 < capAttachmentWidth x d := lt_trans hb hw
  have hp : q ∈ capAttachmentOriginalPiece x d S.completion := by
    change actualAttachedTime d.disk q < (1 + capAttachmentWidth x d) + 1
    linarith
  let r : capAttachmentOriginalPiece x d S.completion := ⟨q, hp⟩
  exact ⟨r, rfl, originalCore_mem_retained x d S.completion w.Q.beta hb r hq⟩

/-- A point omitted from the exact original retained mask lies beyond
time 2, hence beyond the strict reference-flat threshold 1. -/
theorem omitted_original_gt_two (q : Completion.Ambient d.disk)
    (hq : q ∉ retainedAmbient x d n hn S anchor w) :
    2 < actualAttachedTime d.disk q := by
  exact lt_of_not_ge (fun h => hq (original_core_retained x d n hn S anchor w q h))

theorem omitted_original_strict_tail (q : Completion.Ambient d.disk)
    (hq : q ∉ retainedAmbient x d n hn S anchor w) :
    1 < actualAttachedTime d.disk q := by
  have h := omitted_original_gt_two x d n hn S anchor w q hq
  linarith

/-- No point in the full common finite band is discarded by the actual
shrunk mask.  The same statement applies on each original end. -/
theorem literal_common_band_retained (r : capAttachmentOriginalPiece x d S.completion)
    (hr : actualAttachedTime d.disk r.val ∈
      Ioo (2 + w.B.gamma / 3) (2 + 2 * w.B.gamma / 3)) :
    r ∈ retainedOriginalOpen x d S.completion w.Q.beta := by
  change actualAttachedTime d.disk r.val < 2 + w.Q.beta
  have hg := same_gamma_positive x d n hn S anchor w
  rw [w.beta_eq]
  linarith [hr.2]

theorem literal_side_band_retained (side : Bool) :
    retainedSideBand x d n hn S anchor w.B side ⊆
      (retainedOriginalOpen x d S.completion w.Q.beta : Set _) := by
  intro r hr
  exact literal_common_band_retained x d n hn S anchor w r hr.2

/-- Both original source bands are the actual right-inclusion images,
at exactly the same gamma which controls the retained mask. -/
theorem both_literal_source_bands :
    w.Q.beta = w.B.gamma ∧
    incomingSourceBand x d n hn S anchor w.B =
      rightInclusion (actualTwoCapOverlap x d S.completion) ''
        retainedSideBand x d n hn S anchor w.B false ∧
    outgoingSourceBand x d n hn S anchor w.B =
      rightInclusion (actualTwoCapOverlap x d S.completion) ''
        retainedSideBand x d n hn S anchor w.B true :=
  ⟨w.beta_eq, incomingSourceBand_eq_image x d n hn S anchor w.B,
    outgoingSourceBand_eq_image x d n hn S anchor w.B⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P044Retained
