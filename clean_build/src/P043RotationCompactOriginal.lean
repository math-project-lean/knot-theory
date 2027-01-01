import P043RotationSameCutoff
import P043RotationCompactOriginalSource

/-! The original A-column of the actual compact rotation. Its input is an
arbitrary original full native one-form core. The output is the literal
same-Q selected compact core. Smoothness, all arrows, and compact support
are consequences of the original geometric suppliers. -/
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

def one (i : Normalized809Index x d n S) (z : E4) : E4→L[ℝ]AdjointModel :=
  P043RotationCanonicalSection.multipliedOne w.Q.D7.charts
    (source x d n S hn anchor w hS hAb pos hR R s) f i z

theorem same_beta : w.Q.D7.charts.beta=w.B.D.charts.beta := by
  exact congrArg (fun Q7 : GG07Data x d n S hn=>Q7.charts.beta) w.chart_eq

theorem one_smooth (i : Normalized809Index x d n S) :
    ContDiffOn ℝ ∞ (one x d n S hn anchor w hS hAb pos hR R s i)
      (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain :=
  P043RotationCanonicalSection.multipliedOne_smooth
    (x:=x) (d:=d) (n:=n) (S:=S) (hn:=hn) w.Q.D7.charts w.Q.g w.Q.D5
    (D:=QF) (I:=AllRetainedIndex x d n S) (index:=allRetainedIndex x d n S)
    (source x d n S hn anchor w hS hAb pos hR R s)
    (source_one_smooth x d n S hn anchor w hS hAb pos hR R s)
    f (cutoff_smooth x d n S hn anchor w.B w.Q.D7.charts.beta
      (same_beta x d n S hn anchor w)) (support_source x d n S hn anchor w.B w.Q.D7.charts.beta
      (same_beta x d n S hn anchor w)) i

theorem one_covariant {i j : Normalized809Index x d n S}
    (A : P026FullBundle.Arrow x d n S hn w.Q.D7.charts.beta i j)
    (z : E4) (hz : z∈A.base.source) (v : E4) :
    one x d n S hn anchor w hS hAb pos hR R s j (A.base z) (fderiv ℝ A.base z v)=
      (QF).E A z (one x d n S hn anchor w hS hAb pos hR R s i z v) :=
  P043RotationCanonicalSection.multipliedOne_covariant w.Q.D7.charts
    (D:=QF) (I:=AllRetainedIndex x d n S) (index:=allRetainedIndex x d n S)
    (source x d n S hn anchor w hS hAb pos hR R s) f A z hz v

def core : P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7 (CoreData).D28 (CoreData).D29 :=
  P043RotationSelectedCore.core x d n S hS hAb anchor hn w.Q.D7 (CoreData).D28 (CoreData).D29
    (one x d n S hn anchor w hS hAb pos hR R s)
    (one_smooth x d n S hn anchor w hS hAb pos hR R s)
    (one_covariant x d n S hn anchor w hS hAb pos hR R s)
    univ isCompact_univ (fun _ _ _ hp => False.elim (hp (mem_univ _)))

#check one_smooth
#check core
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactOriginal
