import P043RotationSameCutoff
import P043RotationOriginalSourceReadbacks
import P043RotationCanonicalGlue
import P043RotationSelectedCore

set_option linter.unusedSectionVars false

/-! The actual original SOURCE and its smooth one-form readback. This
separate module preserves the expensive native source proof so subsequent
compact-column checks reuse its independently checked object. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactOriginal
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG41Original
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open SourceActualTwoCapCompact001
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P037OriginalSourceSections P037PairedNative P037SameWitness
open KnotHolonomy.FullContracts20261013.ASDNormalConventions

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) [NeZero n]
  (anchor : Circle) (w : Paired x d n S hn anchor)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion

local notation "CoreData" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "f" => P043RotationPhysicalCutoff.fC x d n S hn anchor w.B


variable (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1) (s : OriginalCore S 1 R)

def source : AllRetainedSourceSection x d n S hn w.Q.D7.charts.beta QF :=
  P043RotationOriginalSource.sourceSection x d n S hn anchor w hS hAb pos hR R s

theorem source_one_smooth (j : AllRetainedIndex x d n S) :
    ContDiffOn ℝ ∞ ((source x d n S hn anchor w hS hAb pos hR R s).one j)
      (normalized809Family x d n S hn w.Q.D7.charts.beta
        (allRetainedIndex x d n S j)).domain := by
  have h := P043RotationOriginalSource.one_smooth x d n S hn w.Q.D7.charts.beta R s j
  apply h.congr
  intro z hz
  apply ContinuousLinearMap.ext
  intro v
  exact (P043RotationOriginalSource.sourceSection_one x d n S hn anchor w hS hAb pos hR R s j z v).trans
    (P043RotationOriginalSource.one_apply x d n S R s j z v).symm

#print axioms source
#print axioms source_one_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactOriginal
