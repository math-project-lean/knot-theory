import P053E29OriginalNativeSigned

import P053E29OriginalFlatSignedFoundation

/-! The existing global finite-action condition, read in actual tangent
slots and then in a genuine global coordinate. This is the signed-core
bridge needed by the physical quotient atlas. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192

open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationNativeCoordinates
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P037MetricGluing P039FlatSignedSource

universe u v w r
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor)
  {M : Type v} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type r} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {m : ℕ} {ι : Type v}
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (covers : ∀ p : M, ∃ i, p ∈ (C i).source)
  (base : ZMod n → Diffeomorph I I M M ∞)

local notation "V" => InitialFibre x d S hS hAb anchor

theorem signedInclusion_signed
    (s : SignedCore x d S hS hAb anchor D26 I C covers base) :
    OrderedSigned x d S hS hAb anchor D26 I C covers base
      (signedInclusion x d S hS hAb anchor D26 I C covers base s) := by
  intro k i j z hz v
  exact globalSigned_all_slots x d S hS hAb anchor D26 I C covers base 1
    s.val s.property k i j z hz v

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationNativeCoordinates
