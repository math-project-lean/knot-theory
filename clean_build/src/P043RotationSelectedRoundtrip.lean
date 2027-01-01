import P043RotationSelectedSourceSmooth
import P043RotationCanonicalReadbacks

/-! Full normalized readback of the actual selected-core construction.
The selected chart cover and original full-arrow laws make this a true
round trip on every normalized native chart, including the axes. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedRoundtrip
open Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P037OriginalSourceSections P043RotationCanonicalSection
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hn : 0<n) (D7 : GG07Data x d n S hn)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (D28 : GG28Data x d n S hS hAb anchor hn D7)
  (D29 : GG29Data x d n S hS hAb anchor hn D7 D28)
  (g : CapFilledCarrier x d n→E4→L[ℝ]E4→L[ℝ]ℝ)
  (D5 : GG05Data x d n S hn g D7.charts.beta)
  (s : Normalized809Index x d n S→E4→E4→L[ℝ]AdjointModel)
  (hsm : ∀i,ContDiffOn ℝ ∞ (s i) (normalized809Family x d n S hn D7.charts.beta i).domain)
  (hcov : ∀ {i j} (A : Arrow x d n S hn D7.charts.beta i j) z,
    z∈A.base.source→∀v:E4,s j (A.base z) (fderiv ℝ A.base z v)=D29.ordinary.family.E A z (s i z v))
  (K : Set (ActualTwoCapAttachment x d S.completion)) (hK : IsCompact K)
  (hsup : ∀i z,z∈(normalized809Family x d n S hn D7.charts.beta i).domain→
    (normalized809Family x d n S hn D7.charts.beta i).projection z∉K→s i z=0)
local notation "core" => P043RotationSelectedCore.core x d n S hS hAb anchor hn D7 D28 D29 s hsm hcov K hK hsup
local notation "sec" => P043RotationSelectedSource.sourceSection x d n S hS hAb anchor hn D7 D28 D29 core

theorem selected_one (i : D7.native.Chart) (z : E4) (hz : z∈D7.native.domain i) :
    (sec).one i z=s (D7.charts.finite.index i) z := by
  apply ContinuousLinearMap.ext
  intro v
  change P043RotationSelectedSource.one x d n S hS hAb anchor hn D7 D28 D29 core i z v=
    s (D7.charts.finite.index i) z v
  exact (P043RotationSelectedSource.one_apply x d n S hS hAb anchor hn D7 D28 D29 core i z v).trans
    (P043RotationSelectedCore.family_read x d n S hS hAb anchor hn D7 s i z hz (fun _=>v))

include g D5 in
theorem full_one (i : Normalized809Index x d n S) (z : E4)
    (hz : z∈(normalized809Family x d n S hn D7.charts.beta i).domain) :
    (P043RotationSelectedSource.fullSection x d n S hS hAb anchor hn D7 D28 D29 core).one i z=s i z := by
  have hdom := P043RotationSelectedSource.sourceDomain_all x d n S hn D7 g D5 i z hz
  obtain ⟨j,A,hA⟩ := hdom
  change canonicalOne sec i z=s i z
  rw [canonicalOne_eqOn_fixed sec j A hA]
  apply ContinuousLinearMap.ext
  intro v
  change (D29.ordinary.family.E A z).symm ((sec).one j (A.base z) (fderiv ℝ A.base z v))=s i z v
  rw [selected_one x d n S hS hAb anchor hn D7 D28 D29 s hsm hcov K hK hsup j
    (A.base z) (A.target (A.base.map_source hA)),hcov A z hA v,
    LinearIsometryEquiv.symm_apply_apply]

#print axioms full_one
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedRoundtrip
