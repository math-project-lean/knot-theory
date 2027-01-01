import P043RotationSelectedSourceSmooth
import P043RotationFullOrderedSection
import P043RotationOriginalSourceBase

/-! The literal full normalized ordered one-form of an unchanged selected
compact core. Shared by the independent inverse compact and cap columns. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 8192
open Set Function Topology
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactToOriginal
open Geometry.GG02 Geometry.GG02.NormalizedFamily809
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open P037SameWitness P037PairedNative P026FullFamilyGroupoid P026FullBundle
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
def fullData
    (s : P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7
      (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D28
      (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D29) :
    P043RotationFullOrderedSection.Data
      (originalCoefficientFamily x d n S hn anchor w hS hAb pos hR) 1 :=
  P043RotationFullOrderedSection.one
    (P043RotationSelectedSource.fullSection x d n S hS hAb anchor hn w.Q.D7
      (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D28
      (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D29 s)
    (P043RotationSelectedSource.full_one_smooth x d n S hS hAb anchor hn w.Q.D7
      (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D28
      (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D29 s
      w.Q.g w.Q.D5)

#print axioms fullData

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactToOriginal
