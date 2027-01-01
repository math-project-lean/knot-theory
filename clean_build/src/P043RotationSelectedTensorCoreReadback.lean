import P043RotationSelectedTensorValue

/-! Generic uniqueness of the same selected ordered core from its original
coordinate readback. Every geometry/core/support input remains a variable. -/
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
local notation "R" => D29.tensor.ordered r

variable (s : Normalized809Index x d n S→ E4→ NativeOrdered 4 r AdjointModel)


theorem core_eq_of_read
    (hsm : ∀ i,ContDiffOn ℝ ∞ (s i) (normalized809Family x d n S hn D7.charts.beta i).domain)
    (hcov : ∀ {i j} (A : Arrow x d n S hn D7.charts.beta i j) z,
      z∈A.base.source→∀ v:Fin r→E4,s j (A.base z) (fun k=>fderiv ℝ A.base z (v k))=
        D29.ordinary.family.E A z (s i z v))
    (K : Set (ActualTwoCapAttachment x d S.completion)) (hK : IsCompact K)
    (hsup : ∀ i z,z∈(normalized809Family x d n S hn D7.charts.beta i).domain→
      (normalized809Family x d n S hn D7.charts.beta i).projection z∉K→s i z=0)
    (t : Core x d n S hS hAb anchor hn D7 D28 D29 r)
    (hread : ∀ i z, z∈D7.native.domain i → ∀ v : Fin r→E4,
      selectedCoordinates x d n S hS hAb anchor hn D7 i (t.val i z v)=
        s (D7.charts.finite.index i) z v) :
    core x d n S hS hAb anchor hn D7 D28 D29 r s hsm hcov K hK hsup=t := by
  apply NativeCompactCore.ext_on
  intro i z hz
  apply ContinuousMultilinearMap.ext
  intro v
  apply (e i).injective
  have hvalue := core_value x d n S hS hAb anchor hn
    D7 D28 D29 r s hsm hcov K hK hsup i z
  have hreadValue := congrArg
    (fun T : NativeOrdered 4 r (F i) => e i (T v)) hvalue
  have hfamily := family_read x d n S hS hAb anchor hn D7 r s i z hz v
  have hchain := hreadValue.trans (hfamily.trans (hread i z hz v).symm)
  exact hchain


#print axioms core_eq_of_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedTensorCore
