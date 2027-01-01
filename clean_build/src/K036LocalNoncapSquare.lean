import P053KernelApplication
import P043SourceLocalInverseCompactReadbacksPrefixAssembly
import P043SourceLocalInverseIncomingLinearPrefixAssembly
import P043CapsOriginalConstructorPrefix
import P043SourceLocalInverseOutgoingColumnFinalAssembly
import P043OutgoingColumnLinearMap
import P043SourceLocalInversePhysical027
import P043SourceLocalInversePhysical051_053
import P043SourceLocalInversePhysical025_026
import P043SourceLocalInversePhysical040_045
import P043SourceLocalInversePhysical033_039
import P043SourceLocalInversePhysical046_050
import P043SourceLocalInversePhysical028
import P043SourceLocalInverseOriginalColumnAssembly
import P043SourceLocalInversePhysical024
import P043SourceLocalInversePhysical054_060
set_option linter.unusedSectionVars false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
/-! Original helper P043RotationCompactOriginalRoundtrip; exact post-import bytes follow. -/
section SourceAssemblyPart6

/-! The actual original→compact→original term equals fA squared times
the original physical tensor. Full native source readings include axes;
the global physical reading follows through true ordinary parameters. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Topology Bundle Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactOriginalRoundtrip
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open P037SameWitness P037PairedNative P037OriginalSourceSections
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry P026Ordinary
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "f" => P043RotationPhysicalCutoff.fC x d n S hn anchor w.B
local notation "fA" => P043RotationPhysicalCutoff.fA x d n S hn anchor w.B
local notation "proj" i => (normalized809Family x d n S hn w.Q.D7.charts.beta i).projection
local notation "dom" i => (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain
variable (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) 1)
local notation "forward" s => P043RotationCompactOriginal.core x d n S hn anchor w hS hAb pos hR R1 s
local notation "backward" s => P043RotationCompactToOriginal.core x d n S hS hAb anchor hn w pos hR s R1
local notation "data" s => P043RotationCompactToOriginal.fullData x d n S hS hAb anchor hn w pos hR s

theorem forward_data_noncap (s : OriginalCore S 1 R1)
    (j : P026NoncapBundle.Index x d n S) (z : E4)
    (hz : z∈dom (.inr (.inr j))) (v : Fin 1→E4) :
    (data (forward s)).value (.inr (.inr j)) z v=
      f ((proj (.inr (.inr j))) z) • P043RotationNoncap.ordered x d n S R1 s j z v := by
  let k : AllRetainedIndex x d n S := ⟨.inr (.inr j),⟨j,rfl⟩⟩
  have hData := P043RotationCompactToOriginal.fullData_read
    x d n S hS hAb anchor hn w pos hR (forward s) (.inr (.inr j)) z v
  have hFull := congrArg (fun L : E4→L[ℝ]AdjointModel => L (v 0))
    (P043RotationCompactReadbacks.original_full_one
      x d n S hS hAb anchor hn w pos hR R1 s (.inr (.inr j)) z hz)
  have hCanonical := congrArg (fun L : E4→L[ℝ]AdjointModel => L (v 0))
    (P043RotationCanonicalSection.multipliedOne_on_source w.Q.D7.charts
      (P043RotationCompactOriginal.source x d n S hn anchor w hS hAb pos hR R1 s)
      f w.Q.g w.Q.D5 k z hz)
  have hSection := P043RotationOriginalSource.sourceSection_one
    x d n S hn anchor w hS hAb pos hR R1 s k z (v 0)
  have hk : P043RotationOriginalSource.noncapIndex x d n S k=j :=
    P043RotationOriginalSource.noncapIndex_mk x d n S j
  have hv : (fun _ : Fin 1=>v 0)=v := by
    funext a
    exact congrArg v (Subsingleton.elim 0 a)
  have hIndex := congrArg
    (fun q : P026NoncapBundle.Index x d n S =>
      P043RotationNoncap.ordered x d n S R1 s q z (fun _ : Fin 1 => v 0)) hk
  have hSlots := congrArg
    (fun vv : Fin 1→E4 => P043RotationNoncap.ordered x d n S R1 s j z vv) hv
  have hWeighted := congrArg
    (fun value : AdjointModel => f ((proj (.inr (.inr j))) z) • value)
    (hSection.trans (hIndex.trans hSlots))
  exact hData.trans (hFull.trans (hCanonical.trans hWeighted))

private theorem twiceScaled (r : ℝ) (x y z : AdjointModel)
    (h : x = r • y) (k : y = r • z) : x = r ^ 2 • z := by
  rw [h,k,smul_smul,pow_two]

theorem noncap_square (s : OriginalCore S 1 R1)
    (j : P026NoncapBundle.Index x d n S) (z : E4)
    (hz : z∈dom (.inr (.inr j))) (v : Fin 1→E4) :
    P043RotationNoncap.ordered x d n S R1 (backward (forward s)) j z v=
      f ((proj (.inr (.inr j))) z)^2 • P043RotationNoncap.ordered x d n S R1 s j z v := by
  let hB := P043RotationCompactToOriginal.noncap_read x d n S hS hAb anchor hn w pos hR
    (forward s) R1 j z hz v
  let hF := forward_data_noncap x d n S hS hAb anchor hn w pos hR R1 s j z hz v
  p053_kernel_application (twiceScaled (f ((proj (.inr (.inr j))) z))
    (P043RotationNoncap.ordered x d n S R1 (backward (forward s)) j z v)
    ((data (forward s)).value (.inr (.inr j)) z v)
    (P043RotationNoncap.ordered x d n S R1 s j z v)) [hB,hF]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactOriginalRoundtrip

end
end SourceAssemblyPart6

