import P043RotationOriginalSource
import P043RotationOrdinarySmooth

/-! Native smoothness of the produced full retained SOURCE section. Both
the normal branch, including the axis, and the actual ordinary branch
come from the unchanged original compact core. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOriginalSource
open Geometry.GG02 Geometry.GG02.NormalizedFamily809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG02.Reentry996
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P026Ordinary P037OriginalSourceSections P037PairedNative
open KnotHolonomy.FullContracts20261013.ASDNormalConventions

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (hn : 0<n) (β : ℝ)

theorem noncap_ordered_smooth {r : ℕ}
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) r) (s : OriginalCore S r R)
    (i : P026NoncapBundle.Index x d n S) :
    ContDiffOn ℝ ∞ (P043RotationNoncap.ordered x d n S R s i)
      (normalized809Family x d n S hn β (.inr (.inr i))).domain := by
  rcases i with ⟨p,a⟩ | ⟨q,a⟩
  · exact P043RotationRetained.ordered_smooth x d n S hn β p a R s
  · exact P043RotationOrdinary.ordered_smooth x d n S R s q a β

theorem one_smooth
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 1) (s : OriginalCore S 1 R)
    (i : AllRetainedIndex x d n S) :
    ContDiffOn ℝ ∞ (one x d n S R s i)
      (normalized809Family x d n S hn β (allRetainedIndex x d n S i)).domain := by
  have h := (continuousMultilinearCurryFin1 ℝ E4 AdjointModel).contDiff.comp_contDiffOn
    (noncap_ordered_smooth x d n S hn β R s (noncapIndex x d n S i))
  change ContDiffOn ℝ ∞ (one x d n S R s i)
    (normalized809Family x d n S hn β (.inr (.inr (noncapIndex x d n S i)))).domain at h
  change ContDiffOn ℝ ∞ (one x d n S R s i)
    (normalized809Family x d n S hn β i.val).domain
  rwa [noncapIndex_read x d n S i]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOriginalSource
