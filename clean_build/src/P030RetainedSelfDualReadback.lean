import P030RetainedOriginalHodge

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
open P026OriginalContext GG28Construction
open Geometry.GG02 Geometry.GG02.Reentry983 Geometry.GG02.Reentry984
open Geometry.GG06.Rescue809
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricRegularity
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverTangentBasis
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (hn : 0 < n) (anchor : Circle)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (Q : C0 x d n S hn anchor)

theorem retainedOriginalTwoForm_injective (i : Q.D7.native.Chart)
    (p : Completion.Surface d.disk) (a : retained949Domain x d n S p)
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart) :
    Injective (retainedOriginalTwoForm x d n S hS hAb hn anchor Q i p a z) := by
  intro A B h
  apply ContinuousAlternatingMap.ext
  intro v
  let L := retained950NativeGauge (retained984Weight x d n S p a.val)
  choose w hw using fun j : Fin 2 => (actualAtlasCoverTangent_bijective S hS p z).2 (v j)
  have hslots : (fun j => coverTangent n (S.atlas.charts p).chart z (L.symm (L (w j)))) = v := by
    funext j
    rw [L.symm_apply_apply]
    exact hw j
  have hh := congrArg (fun T => T (fun j => L (w j))) h
  rw [retainedOriginalTwoForm_true_slots, retainedOriginalTwoForm_true_slots, hslots] at hh
  exact (retainedOriginalFibreReadout x d n S hS hAb hn anchor Q i p z).injective hh

/-- The fixed-point condition is exactly the old original self-duality
condition, with faithful true tangent and fibre transport. -/
theorem retained_exact_original_selfDual_iff
    (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,a⟩)))
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart)
    (hz : retained950NativeGauge (retained984Weight x d n S p a.val) z.val ∈ Q.D7.native.domain i)
    (A : TangentSpace (𝓡 4) (coverPoint n (S.atlas.charts p).chart z)
      [⋀^Fin 2]→L[ℝ] Fiber S.bundle (coverPoint n (S.atlas.charts p).chart z)) :
    let L := retained950NativeGauge (retained984Weight x d n S p a.val)
    (originalSelectedHodge x d n S hS hAb anchor hn Q).star i (L z.val)
      (retainedOriginalTwoForm x d n S hS hAb hn anchor Q i p a z A) =
      retainedOriginalTwoForm x d n S hS hAb hn anchor Q i p a z A ↔
    hodgeAt S.completion S.metricData.metric (coverPoint n (S.atlas.charts p).chart z) A = A := by
  dsimp only
  rw [retained_exact_original_hodgeAt x d n S hS hAb hn anchor Q i p a hi z hz A]
  exact (retainedOriginalTwoForm_injective x d n S hS hAb hn anchor Q i p a z).eq_iff

#print axioms retainedOriginalTwoForm_injective
#print axioms retained_exact_original_selfDual_iff
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
