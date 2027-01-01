import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24ActualLocalColumn
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint EndpointIndexContracts
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open GG20 GG22 GG17PhysicalConnection GG21PhysicalODEReadback GG21NativeTransportRegularity
open GG21NativeTransportCoefficient GG21EndCoverFrameChange GG21AdjointConjugation
open GG13CoverLift GG13CoverNative GG21WithinEndpoint GG21EndBoundaryCurve
universe u
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (hPositive : PositiveNormalConvention S)
  (anchor : Circle) (D20 : GG20Data x d S anchor)
  (p : Completion.Surface d.disk) (gamma : P→Model 4)
  (hoff : ∀s,gamma s ∈ OffAxisSource (G:=S.completion) n (S.atlas.charts p).chart)
  (hend : ∀s,(actualNativeParameterPoint S p gamma hoff s).val ∈ actualEndOpen S.completion true)

open GG01 GG13


theorem actualPhysicalLocalLift_continuousAt_on (q0 q : physicalEndOpen S.completion true)
    (hq : q∈actualPhysicalBranchDomain x d S.completion n q0) :
    ContinuousAt (actualPhysicalLocalLift x d S.completion n q0) q := by
  have hn := (actualPhysicalBranchDomain_open x d S.completion n q0).mem_nhds hq
  have he : actualPhysicalLocalLift x d S.completion n q0 =ᶠ[𝓝 q]
      actualPhysicalBoundaryBranch x d S.completion n q0 := by
    filter_upwards [hn] with z hz
    simp only [actualPhysicalLocalLift,if_pos hz]
  exact ((actualPhysicalBoundaryBranch_continuousOn x d S.completion n q0).continuousAt hn).congr_of_eventuallyEq he

def actualLocalColumnDomain (t0 : P) : Set P :=
  (actualNativeEndPoint x d S p gamma hoff hend) ⁻¹'
    actualPhysicalBranchDomain x d S.completion n (actualNativeEndPoint x d S p gamma hoff hend t0)

theorem actualLocalColumnDomain_center (t0 : P) : t0∈actualLocalColumnDomain x d S p gamma hoff hend t0 :=
  actualPhysicalBranchDomain_center x d S.completion n _

theorem actualLocalColumnDomain_open (t0 : P) (hg : ContDiff ℝ ∞ gamma) :
    IsOpen (actualLocalColumnDomain x d S p gamma hoff hend t0) :=
  (actualPhysicalBranchDomain_open x d S.completion n _).preimage
    (continuous_iff_continuousAt.mpr (fun t=>actualNativeEndPoint_continuousAt x d S p gamma hoff hend t hg.contDiffAt))

theorem actualNativeSpatialBranch_continuousAt_on (t0 t : P)
    (ht : t∈actualLocalColumnDomain x d S p gamma hoff hend t0)
    (hg : ContDiffAt ℝ ∞ gamma t) :
    ContinuousAt (actualNativeSpatialBranch x d S p gamma hoff hend t0) t :=
  (actualPhysicalLocalLift_continuousAt_on x d S _ _ ht).comp
    (actualNativeEndPoint_continuousAt x d S p gamma hoff hend t hg)

include hPositive D20 in
theorem actualLocalCanonicalNativeColumn_contDiffOn (t0 : P)
    (v : GG26CanonicalFibre.V S hS hAb anchor) (hg : ContDiff ℝ ∞ gamma) :
    ContDiffOn ℝ ∞ (actualLocalCanonicalNativeColumn x d S hS hAb anchor p gamma hoff hend t0 v)
      (actualLocalColumnDomain x d S p gamma hoff hend t0) := by
  intro t ht
  exact (actualNativeFrameParameter_local_smoothAt x d S hS hAb hPositive anchor D20 p gamma hoff hend
    (actualNativeSpatialBranch x d S p gamma hoff hend t0)
    (actualNativeSpatialBranch_projection x d S p gamma hoff hend t0) v t
    (actualNativeSpatialBranch_continuousAt_on x d S p gamma hoff hend t0 t ht hg.contDiffAt) hg.contDiffAt).contDiffWithinAt

include hPositive D20 in
theorem actualLocalCanonicalNativeColumn_native_equation (t0 t w : P)
    (v : GG26CanonicalFibre.V S hS hAb anchor) (hg : ContDiffAt ℝ ∞ gamma t)
    (hdom : t∈actualLocalColumnDomain x d S p gamma hoff hend t0)
    (ht : 1 < actualAttachedTime d.disk (actualNativeParameterPoint S p gamma hoff t).val) :
    fderiv ℝ (actualLocalCanonicalNativeColumn x d S hS hAb anchor p gamma hoff hend t0 v) t w +
      actualReferenceCoverCoefficients S hS p (gamma t) (fderiv ℝ gamma t w)
        (actualLocalCanonicalNativeColumn x d S hS hAb anchor p gamma hoff hend t0 v t)=0 := by
  have h := actualNativeFrameParameter_fderiv x d S hS hAb hPositive anchor D20 p gamma hoff hend
    (actualNativeSpatialBranch x d S p gamma hoff hend t0)
    (actualNativeSpatialBranch_projection x d S p gamma hoff hend t0) v t w
    (actualNativeSpatialBranch_continuousAt_on x d S p gamma hoff hend t0 t hdom hg) hg ht
  change fderiv ℝ (actualLocalCanonicalNativeColumn x d S hS hAb anchor p gamma hoff hend t0 v) t w = _ at h
  rw [h]
  exact neg_add_cancel _
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24.actualLocalCanonicalNativeColumn_contDiffOn
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24.actualLocalCanonicalNativeColumn_native_equation
