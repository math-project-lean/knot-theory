import P053KernelApplication
import K036ColumnFullData
import P043SourceLocalInverseIncomingLinearMapAssembly

set_option linter.unusedSectionVars false

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 3300000


section K036ReusedSlice0
section SourceAssemblyPart2

/-! Bundled actual compact forward and inverse columns on the same Paired/Q/B. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactColumns
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre GG28Construction
open P037SameWitness P037PairedNative P037OriginalSourceSections
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "Core" => P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7 (D).D28 (D).D29


variable (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) 1)
local notation "Caps" => P043RotationCompactCaps.CapPair x d n S hS hAb anchor hn w D26
abbrev Input := OriginalCore S 1 R1 × Caps

def forward : Input x d n S hS hAb anchor hn w D26 R1→ₗ[ℝ]Core :=
  (P043RotationCompactOriginal.linear x d n S hn anchor w hS hAb pos hR R1).comp
      (LinearMap.fst ℝ (OriginalCore S 1 R1) Caps)+
    (P043RotationCompactCaps.linear x d n S hS hAb anchor hn w pos hR D26).comp
      (LinearMap.snd ℝ (OriginalCore S 1 R1) Caps)

theorem forward_read (a : Input x d n S hS hAb anchor hn w D26 R1)
    (i : w.Q.D7.native.Chart) (z : E4) (hz : z∈w.Q.D7.native.domain i) (v : Fin 1→E4) :
    selectedCoordinates x d n S hS hAb anchor hn w.Q.D7 i
      ((forward x d n S hS hAb anchor hn w pos hR D26 R1 a).val i z v)=
      P043RotationCompactOriginal.one x d n S hn anchor w hS hAb pos hR R1 a.1
          (w.Q.D7.charts.finite.index i) z (v 0)+
        P043RotationCompactCaps.one x d n S hS hAb anchor hn w pos hR D26 a.2.1 a.2.2
          (w.Q.D7.charts.finite.index i) z (v 0) := by
  let h₁ := P043RotationCompactOriginal.core_read x d n S hn anchor w hS hAb pos hR R1 a.1 i z hz v
  let h₂ := P043RotationCompactCaps.core_read x d n S hS hAb anchor hn w pos hR D26 a.2 i z hz v
  let r := selectedCoordinates x d n S hS hAb anchor hn w.Q.D7 i
  let u := (P043RotationCompactOriginal.core x d n S hn anchor w hS hAb pos hR R1 a.1).val i z v
  let v' := (P043RotationCompactCaps.core x d n S hS hAb anchor hn w pos hR D26 a.2.1 a.2.2).val i z v
  p053_kernel_application ((map_add r u v').trans (congrArg₂ (· + ·) h₁ h₂)) []

variable (a : incomingCapBall)

def backward : Core→ₗ[ℝ]Input x d n S hS hAb anchor hn w D26 R1 :=
  (P043RotationCompactToOriginal.linear x d n S hS hAb anchor hn w pos hR R1).prod
    ((P043RotationCompactToIncoming.linear x d n S hS hAb anchor hn w pos hR D26 a).prod
      (P043RotationCompactToOutgoing.linear x d n S hS hAb anchor hn w pos hR D26))

#print axioms forward
#print axioms backward
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactColumns

end
end SourceAssemblyPart2
end K036ReusedSlice0
