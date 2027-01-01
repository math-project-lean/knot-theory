import P043RotationSelectedTensorValue

/-! Generic uniqueness from the actual value of an existing selected core.
The original core constructor, geometry, and support witnesses are unchanged. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192
open Set Function Filter Topology
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedTensorCore
open Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P026FullFamilyGroupoid P026SelectedFamilyBundle
open P037OriginalSourceSections
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hn : 0<n) (D7 : GG07Data x d n S hn)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (D28 : GG28Data x d n S hS hAb anchor hn D7)
  (D29 : GG29Data x d n S hS hAb anchor hn D7 D28) (r : ℕ)
local notation "F" => selectedFibre x d n S hS hAb anchor hn D7
local notation "e" => selectedCoordinates x d n S hS hAb anchor hn D7
variable (s : Normalized809Index x d n S→E4→NativeOrdered 4 r AdjointModel)


/-- Both cores use the original selected geometry. The first core's actual
value and the second core's original coordinate readback determine equality. -/
theorem eq_of_family_value_read
    (a t : Core x d n S hS hAb anchor hn D7 D28 D29 r)
    (hvalue : ∀ i z, a.val i z=family x d n S hS hAb anchor hn D7 r s i z)
    (hread : ∀ i z, z∈D7.native.domain i → ∀ v : Fin r→E4,
      selectedCoordinates x d n S hS hAb anchor hn D7 i (t.val i z v)=
        s (D7.charts.finite.index i) z v) : a=t := by
  apply NativeCompactCore.ext_on
  intro i z hz
  apply ContinuousMultilinearMap.ext
  intro v
  apply (e i).injective
  have hv := congrArg (fun T : NativeOrdered 4 r (F i) => e i (T v)) (hvalue i z)
  exact hv.trans
    ((family_read x d n S hS hAb anchor hn D7 r s i z hz v).trans
      (hread i z hz v).symm)


#print axioms eq_of_family_value_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedTensorCore
