import P043SourceLocalInverseCompactReadbacksPrefixAssembly
import P043RotationTwoBlockAlgebra
import P043WeightedChannelCores
import P043N01CompactReceiver
import P043WeightedCompactOriginalRead
import P043WeightedCanonicalGlue
import P043CoreCapCylinderRoundtrip
import P043RotationCompactOriginalLinear
import P043OriginalOutgoingPhysicalSource
import P043SourceLocalInverseIncomingLinearPrefixAssembly
import P043SourceLocalInverseCoreReadPrefixAssembly
import P043SourceLocalInverseOutgoingColumnFinalAssembly
import P043OutgoingColumnLinearMap
import P043SourceLocalInverseOriginalColumnAssembly
import P043SourceLocalInversePhysical051_053
import P043SourceLocalInversePhysical025_026
import P043SourceLocalInversePhysical046_050
import P043SourceLocalInversePhysical028
import P043SourceLocalInversePhysical033_039
import P043SourceLocalInversePhysical040_045
import P043SourceLocalInversePhysical027
import P043SourceLocalInversePhysical054_060
import P043SourceLocalInversePhysical024
set_option linter.unusedSectionVars false

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

section K036ReusedSlice0


/-! Literal source/inverse helper assembly; original file scopes are isolated below. -/

/-! Original helper P043RotationCompactCanonicalReadbacks; exact post-import bytes follow. -/
section SourceAssemblyPart1

/-! Literal full normalized ordered readings and zero-support readings
for the two existing compact columns. No alternate core is constructed. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 3300000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactReadbacks
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre GG28Construction
open P037SameWitness P037PairedNative P037OriginalSourceSections
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "proj" i:arg => (normalized809Family x d n S hn w.Q.D7.charts.beta i).projection
local notation "dom" i => (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain
local notation "f" => P043RotationPhysicalCutoff.fC x d n S hn anchor w.B
local notation "g" => P043RotationPhysicalCutoff.gC x d n S hn anchor w.B
local notation "fullData" s => P043RotationCompactToOriginal.fullData x d n S hS hAb anchor hn w pos hR s
variable (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) 1)
  (s : OriginalCore S 1 R1)
local notation "Cf" => P043RotationCompactOriginal.core x d n S hn anchor w hS hAb pos hR R1 s
local notation "srcA" => P043RotationCompactOriginal.source x d n S hn anchor w hS hAb pos hR R1 s

private theorem zeroByScale {r : ℝ} {u v : AdjointModel}
    (hr : r = 0) (hu : u = r • v) : u = 0 := by rw [hu,hr,zero_smul]

theorem original_full_data (i : Normalized809Index x d n S) (z : E4) (hz : z∈dom i)
    (v : Fin 1→E4) :
    (fullData Cf).value i z v=f ((proj i) z) • canonicalOne srcA i z (v 0) := by
  have h := congrArg (fun F : E4→L[ℝ]AdjointModel=>F (v 0))
    (original_full_one x d n S hS hAb anchor hn w pos hR R1 s i z hz)
  let hRead := P043RotationCompactToOriginal.fullData_read x d n S hS hAb anchor hn w pos hR
    Cf i z v
  p053_kernel_application (hRead.trans h) []

theorem original_full_data_zero (i : Normalized809Index x d n S) (z : E4) (hz : z∈dom i)
    (hf : f ((proj i) z)=0) : (fullData Cf).value i z=0 := by
  apply ContinuousMultilinearMap.ext
  intro v
  p053_kernel_application (zeroByScale hf (original_full_data x d n S hS hAb anchor hn w pos hR R1 s i z hz v)) []

variable
  (si : P043RotationIncomingCapSource.CapCore n x d S hS hAb anchor D26)
  (so : P043RotationOutgoingPhysicalSource.QuotientCapCore x d n S hS hAb anchor hn w D26 1)
local notation "Cg" => P043RotationCompactCaps.core x d n S hS hAb anchor hn w pos hR D26 si so
local notation "srcB" => P043RotationCompactCaps.source x d n S hS hAb anchor hn w pos hR D26 si so

theorem caps_full_data (i : Normalized809Index x d n S) (z : E4) (hz : z∈dom i)
    (v : Fin 1→E4) :
    (fullData Cg).value i z v=g ((proj i) z) • canonicalOne srcB i z (v 0) := by
  have h := congrArg (fun F : E4→L[ℝ]AdjointModel=>F (v 0))
    (caps_full_one x d n S hS hAb anchor hn w pos hR D26 si so i z hz)
  let hRead := P043RotationCompactToOriginal.fullData_read x d n S hS hAb anchor hn w pos hR
    Cg i z v
  p053_kernel_application (hRead.trans h) []

theorem caps_full_data_zero (i : Normalized809Index x d n S) (z : E4) (hz : z∈dom i)
    (hg : g ((proj i) z)=0) : (fullData Cg).value i z=0 := by
  apply ContinuousMultilinearMap.ext
  intro v
  p053_kernel_application (zeroByScale hg (caps_full_data x d n S hS hAb anchor hn w pos hR D26 si so i z hz v)) []

#print axioms original_full_data
#print axioms caps_full_data
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactReadbacks

end
end SourceAssemblyPart1

/-! Original helper P043RotationCompactColumns; exact post-import bytes follow. -/

end K036ReusedSlice0
