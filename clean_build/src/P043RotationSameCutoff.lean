import P043RotationPhysicalCutoffCover

/-! The actual rotation cutoff in the unchanged Q chart family. The
stored same-witness chart equality transports only the native smoothness
and geometric source-coverage statements. -/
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
open P037OriginalSourceSections
open KnotHolonomy.FullContracts20261013.ASDNormalConventions

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n)
  (anchor : Circle)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (B : GG41OriginalSelection x d n S hn anchor)
  (β : ℝ) (hβ : β=B.D.charts.beta)

local notation "f" => P043RotationPhysicalCutoff.fC x d n S hn anchor B

include hβ in
theorem cutoff_smooth (i : Normalized809Index x d n S) :
    ContDiffOn ℝ ∞ (f ∘ (normalized809Family x d n S hn β i).projection)
      (normalized809Family x d n S hn β i).domain := by
  subst β
  exact P043RotationPhysicalCutoff.compact_f_smooth x d n S hn anchor B i

include hβ in
theorem support_source (i : Normalized809Index x d n S) (z : E4)
    (hz : z∈(normalized809Family x d n S hn β i).domain)
    (hp : (normalized809Family x d n S hn β i).projection z∈tsupport f) :
    z∈sourceDomain (hn:=hn) (β:=β) (allRetainedIndex x d n S) i := by
  subst β
  exact P043RotationPhysicalCutoff.f_support_sourceDomain x d n S hn anchor B i z hz hp

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactOriginal
