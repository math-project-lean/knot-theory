import P043RotationCompactOriginalSourceLinearity
import P043RotationCanonicalLinearity

/-! Exact linearity and selected-chart readback of the actual retained
column of the compact rotation. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactOriginal
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 GG28Construction
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P037OriginalSourceSections P037PairedNative P037SameWitness
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) [NeZero n]
  (anchor : Circle) (w : Paired x d n S hn anchor)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "e" => selectedCoordinates x d n S hS hAb anchor hn w.Q.D7
variable (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1)

theorem one_add (s t : OriginalCore S 1 R) (i : Normalized809Index x d n S) (z : E4) :
    one x d n S hn anchor w hS hAb pos hR R (s+t) i z=
      one x d n S hn anchor w hS hAb pos hR R s i z+
      one x d n S hn anchor w hS hAb pos hR R t i z := by
  unfold one P043RotationCanonicalSection.multipliedOne
  let cutoff : ℝ := P043RotationPhysicalCutoff.fC x d n S hn anchor w.B
    ((normalized809Family x d n S hn w.Q.D7.charts.beta i).projection z)
  exact (congrArg (fun a : E4 →L[ℝ] AdjointModel => cutoff • a)
    (P043RotationCanonicalSection.canonicalOne_add_of
      (source x d n S hn anchor w hS hAb pos hR R s)
      (source x d n S hn anchor w hS hAb pos hR R t)
      (source x d n S hn anchor w hS hAb pos hR R (s+t))
      (source_one_add x d n S hn anchor w hS hAb pos hR R s t) i z)).trans
    (smul_add cutoff
      (P037OriginalSourceSections.canonicalOne
        (source x d n S hn anchor w hS hAb pos hR R s) i z)
      (P037OriginalSourceSections.canonicalOne
        (source x d n S hn anchor w hS hAb pos hR R t) i z))


theorem one_smul (c : ℝ) (s : OriginalCore S 1 R) (i : Normalized809Index x d n S) (z : E4) :
    one x d n S hn anchor w hS hAb pos hR R (c•s) i z=
      c•one x d n S hn anchor w hS hAb pos hR R s i z := by
  unfold one P043RotationCanonicalSection.multipliedOne
  let cutoff : ℝ := P043RotationPhysicalCutoff.fC x d n S hn anchor w.B
    ((normalized809Family x d n S hn w.Q.D7.charts.beta i).projection z)
  exact (congrArg (fun a : E4 →L[ℝ] AdjointModel => cutoff • a)
    (P043RotationCanonicalSection.canonicalOne_smul_of
      (source x d n S hn anchor w hS hAb pos hR R s)
      (source x d n S hn anchor w hS hAb pos hR R (c•s)) c
      (source_one_smul x d n S hn anchor w hS hAb pos hR R c s) i z)).trans
    (smul_comm cutoff c
      (P037OriginalSourceSections.canonicalOne
        (source x d n S hn anchor w hS hAb pos hR R s) i z))



#print axioms one_add
#print axioms one_smul
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactOriginal
