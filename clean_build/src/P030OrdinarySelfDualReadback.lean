import P030OrdinaryOriginalHodge

/-! Actual fourth-case retained Hodge readback on its unchanged shared
ordinary domain. No claim extends the cap/original-point identification
beyond that shared domain. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
open Set Function Bundle Manifold Filter
open scoped Topology Manifold ContDiff BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
open P026OriginalContext P026Hodge GG28Construction P026Ordinary
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG02.Reentry983
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open GG08Reentry1032
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261114.IntrinsicHodgeCoefficients067
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (hn : 0 < n) (anchor : Circle)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (Q : C0 x d n S hn anchor)
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "e" => selectedBasis x d n S hn Q.D7

theorem ordinaryOriginalTwoForm_injective (i : Q.D7.native.Chart)
    (q : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain) (z : E4)
    (hz : (retained950NativeGauge (retained809OrdinaryWeight x d n S q a.val)).symm z ∈
      (retained949RegularChart x d n S q).domain) :
    Injective (ordinaryOriginalTwoForm x d n S hS hAb hn anchor Q i q a z hz) := by
  intro A B h
  apply ContinuousAlternatingMap.ext
  intro v
  apply (ordinaryOriginalFibreReadout x d n S hS hAb hn anchor Q i q a z).injective
  have hv := congrArg
    (fun T => T (fun j => (ordinaryOriginalTangent x d n S q a z hz).symm (v j))) h
  simpa only [ordinaryOriginalTwoForm_true_slots, ContinuousLinearEquiv.apply_symm_apply] using hv

/-- On the unchanged shared original ordinary piece, selected self-duality
is precisely the literal old original self-duality condition. -/
theorem ordinary_shared_exact_original_selfDual_iff (i : Q.D7.native.Chart)
    (q : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inr ⟨q,a⟩)))
    (z : E4) (hz : z ∈ Q.D7.native.domain i)
    (A : TangentSpace (𝓡 4) (ordinaryPoint x d S q a z)
      [⋀^Fin 2]→L[ℝ] Fiber S.bundle (ordinaryPoint x d S q a z)) :
    let hz' := ordinaryOriginalRaw_source x d n S hn anchor Q i q a hi z hz
    (originalSelectedHodge x d n S hS hAb anchor hn Q).star i z
      (ordinaryOriginalTwoForm x d n S hS hAb hn anchor Q i q a z hz' A) =
      ordinaryOriginalTwoForm x d n S hS hAb hn anchor Q i q a z hz' A ↔
    hodgeAt S.completion S.metricData.metric (ordinaryPoint x d S q a z) A = A := by
  dsimp only
  rw [ordinary_shared_exact_original_hodgeAt x d n S hS hAb hn anchor Q i q a hi z hz A]
  exact (ordinaryOriginalTwoForm_injective x d n S hS hAb hn anchor Q i q a z
    (ordinaryOriginalRaw_source x d n S hn anchor Q i q a hi z hz)).eq_iff

#print axioms ordinaryOriginalTwoForm_injective
#print axioms ordinary_shared_exact_original_selfDual_iff
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
