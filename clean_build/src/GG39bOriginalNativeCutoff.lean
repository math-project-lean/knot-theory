import GG39bNativeCompactCutoff
import GG39bOriginalProductEnds

/-! Native compact-core cutoff for the full ORIGINAL A. The compact set H≤a
is copied by the genuine retained inclusion into the same compact theta.
The native cutoff is supported in the copied H<b region and is extended back
by zero only outside the actual original retained open piece. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 2200000
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bOriginalNative
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261020 PositiveWeightSupply
open GG39bNativeOpen
universe u
structure CoreLevels (x : TargetSpectralPoint) (d : SourceWorkingDisk x) where
  low : ℝ
  high : ℝ
  low_pos : 0<low
  ordered : low<high
  inside_retained : high<(1+capAttachmentWidth x d)+1
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (D7 : GG07Data x d n S hn) (L : CoreLevels x d)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion

def copy : capAttachmentOriginalPiece x d S.completion → ActualTwoCapAttachment x d S.completion :=
  rightInclusion (actualTwoCapOverlap x d S.completion)
theorem copy_isOpenEmbedding : IsOpenEmbedding (copy x d n S) :=
  rightInclusion_isOpenEmbedding (actualTwoCapOverlap x d S.completion)

def closedCore : Set (ActualTwoCapAttachment x d S.completion) :=
  copy x d n S '' {p | actualAttachedTime d.disk p.val≤L.low}
def openCore : Set (ActualTwoCapAttachment x d S.completion) :=
  copy x d n S '' {p | actualAttachedTime d.disk p.val<L.high}

theorem closedCore_compact : IsCompact (closedCore x d n S L) := by
  apply IsCompact.image _ (copy_isOpenEmbedding x d n S).continuous
  apply Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
    (GG39bOriginalCore.height_sublevel_compact x d L.low)
  intro a ha
  refine ⟨⟨a,?_⟩,rfl⟩
  change actualAttachedTime d.disk a < (1+capAttachmentWidth x d)+1
  have h : actualAttachedTime d.disk a≤L.low := ha
  linarith [L.ordered,L.inside_retained]

theorem openCore_open : IsOpen (openCore x d n S L) :=
  (copy_isOpenEmbedding x d n S).isOpenMap _
    (isOpen_lt ((actualAttachedTime_continuous d.disk).comp continuous_subtype_val) continuous_const)

theorem closedCore_subset_openCore : closedCore x d n S L⊆openCore x d n S L := by
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨p,by change actualAttachedTime d.disk p.val<L.high;linarith [show actualAttachedTime d.disk p.val≤L.low from hp,L.ordered],rfl⟩

def thetaCutoff : CompactCutoff (actual1085Atlas x d n S hn D7) (closedCore x d n S L) (openCore x d n S L) :=
  compactCutoff _ _ _ (closedCore_compact x d n S L) (openCore_open x d n S L) (closedCore_subset_openCore x d n S L)

def retainedCutoff (p : capAttachmentOriginalPiece x d S.completion) : ℝ :=
  (thetaCutoff x d n S hn D7 L).scalar (copy x d n S p)

theorem retainedCutoff_continuous : Continuous (retainedCutoff x d n S hn D7 L) :=
  (thetaCutoff x d n S hn D7 L).continuous.comp (copy_isOpenEmbedding x d n S).continuous

theorem retainedCutoff_compact : HasCompactSupport (retainedCutoff x d n S hn D7 L) := by
  have hs : tsupport (thetaCutoff x d n S hn D7 L).scalar⊆range (copy x d n S) :=
    (thetaCutoff x d n S hn D7 L).support.trans (image_subset_range _ _)
  have hc := (copy_isOpenEmbedding x d n S).isEmbedding.isInducing.isCompact_preimage'
    (thetaCutoff x d n S hn D7 L).compact hs
  exact hc.of_isClosed_subset isClosed_closure
    (tsupport_comp_subset_preimage _ (copy_isOpenEmbedding x d n S).continuous)

def originalCutoff : Completion.Ambient d.disk → ℝ :=
  Subtype.val.extend (retainedCutoff x d n S hn D7 L) 0

theorem originalCutoff_at_retained (p : capAttachmentOriginalPiece x d S.completion) :
    originalCutoff x d n S hn D7 L p.val=(thetaCutoff x d n S hn D7 L).scalar (copy x d n S p) :=
  Subtype.val_injective.extend_apply (retainedCutoff x d n S hn D7 L) 0 p

theorem originalCutoff_continuous : Continuous (originalCutoff x d n S hn D7 L) := by
  letI : T2Space (Completion.Ambient d.disk) := S.completion.ambientT2
  exact HasCompactSupport.continuous_extend_zero (capAttachmentOriginalPiece x d S.completion).isOpen
    (retainedCutoff_continuous x d n S hn D7 L) (retainedCutoff_compact x d n S hn D7 L)

theorem originalCutoff_compact : HasCompactSupport (originalCutoff x d n S hn D7 L) := by
  letI : T2Space (Completion.Ambient d.disk) := S.completion.ambientT2
  exact (retainedCutoff_compact x d n S hn D7 L).extend_zero continuous_subtype_val

theorem originalCutoff_range (a : Completion.Ambient d.disk) :
    originalCutoff x d n S hn D7 L a∈Icc 0 1 := by
  classical
  by_cases h : ∃ p : capAttachmentOriginalPiece x d S.completion,p.val=a
  · obtain ⟨p,rfl⟩ := h
    rw [originalCutoff_at_retained]
    exact (thetaCutoff x d n S hn D7 L).range _
  · rw [originalCutoff,Function.extend_apply' _ _ a h]
    norm_num

theorem originalCutoff_support : tsupport (originalCutoff x d n S hn D7 L)⊆
    (actualAttachedTime d.disk) ⁻¹' Iio L.high := by
  letI : T2Space (Completion.Ambient d.disk) := S.completion.ambientT2
  intro a ha
  obtain ⟨p,hp,rfl⟩ := (retainedCutoff_compact x d n S hn D7 L).tsupport_extend_zero_subset continuous_subtype_val ha
  have hθ := tsupport_comp_subset_preimage (thetaCutoff x d n S hn D7 L).scalar
    (copy_isOpenEmbedding x d n S).continuous hp
  obtain ⟨q,hq,heq⟩ := (thetaCutoff x d n S hn D7 L).support hθ
  have he := (copy_isOpenEmbedding x d n S).injective heq
  change actualAttachedTime d.disk q.val<L.high at hq
  change actualAttachedTime d.disk p.val<L.high
  exact he ▸ hq

theorem originalCutoff_one (a : Completion.Ambient d.disk) (ha : actualAttachedTime d.disk a≤L.low) :
    originalCutoff x d n S hn D7 L a=1 := by
  let p : capAttachmentOriginalPiece x d S.completion := ⟨a,by
    change actualAttachedTime d.disk a < (1+capAttachmentWidth x d)+1
    linarith [L.ordered,L.inside_retained]⟩
  rw [show a=p.val from rfl,originalCutoff_at_retained]
  exact (thetaCutoff x d n S hn D7 L).one_nhds.self_of_nhdsSet _ ⟨p,ha,rfl⟩


theorem originalCutoff_one_nhds :
    ∀ᶠ a in 𝓝ˢ {a : Completion.Ambient d.disk | actualAttachedTime d.disk a≤L.low},
      originalCutoff x d n S hn D7 L a=1 := by
  apply eventually_nhdsSet_iff_forall.mpr
  intro a ha
  let p : capAttachmentOriginalPiece x d S.completion := ⟨a,by
    change actualAttachedTime d.disk a < (1+capAttachmentWidth x d)+1
    have ha' : actualAttachedTime d.disk a≤L.low := ha
    linarith [L.ordered,L.inside_retained]⟩
  have hθ : ∀ᶠ y in 𝓝 (copy x d n S p), (thetaCutoff x d n S hn D7 L).scalar y=1 :=
    (thetaCutoff x d n S hn D7 L).one_nhds.filter_mono
      (nhds_le_nhdsSet (show copy x d n S p∈closedCore x d n S L from ⟨p,ha,rfl⟩))
  have hp := (copy_isOpenEmbedding x d n S).continuous.continuousAt.eventually hθ
  have he : ∀ᶠ q in 𝓝 p,originalCutoff x d n S hn D7 L q.val=1 := by
    filter_upwards [hp] with q hq
    rw [originalCutoff_at_retained]
    exact hq
  rw [show a=p.val from rfl,
    ← (capAttachmentOriginalPiece x d S.completion).isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq p]
  exact he

#print axioms thetaCutoff
#print axioms originalCutoff_continuous
#print axioms originalCutoff_support
#print axioms originalCutoff_one
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bOriginalNative
