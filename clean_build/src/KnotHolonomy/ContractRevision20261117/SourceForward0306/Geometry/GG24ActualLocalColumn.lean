import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24NativeParameterODE
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01NativeSpatialBranch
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

def actualLocalCanonicalNativeColumn (t : P) (v : GG26CanonicalFibre.V S hS hAb anchor) : P→AdjointModel :=
  actualNativeFrameParameter x d S hS hAb anchor p gamma hoff hend
    (actualNativeSpatialBranch x d S p gamma hoff hend t)
    (actualNativeSpatialBranch_projection x d S p gamma hoff hend t) v

include hPositive D20 in
theorem actualLocalCanonicalNativeColumn_smoothAt
    (t : P) (v : GG26CanonicalFibre.V S hS hAb anchor) (hg : ContDiffAt ℝ ∞ gamma t) :
    ContDiffAt ℝ ∞ (actualLocalCanonicalNativeColumn x d S hS hAb anchor p gamma hoff hend t v) t :=
  actualNativeFrameParameter_local_smoothAt x d S hS hAb hPositive anchor D20 p gamma hoff hend
    (actualNativeSpatialBranch x d S p gamma hoff hend t)
    (actualNativeSpatialBranch_projection x d S p gamma hoff hend t) v t
    (actualNativeSpatialBranch_continuousAt x d S p gamma hoff hend t hg) hg

include hPositive D20 in
theorem actualLocalCanonicalNativeColumn_fderiv
    (t w : P) (v : GG26CanonicalFibre.V S hS hAb anchor) (hg : ContDiffAt ℝ ∞ gamma t)
    (ht : 1 < actualAttachedTime d.disk (actualNativeParameterPoint S p gamma hoff t).val) :
    fderiv ℝ (actualLocalCanonicalNativeColumn x d S hS hAb anchor p gamma hoff hend t v) t w =
      -(actualReferenceCoverCoefficients S hS p (gamma t) (fderiv ℝ gamma t w)
        (actualLocalCanonicalNativeColumn x d S hS hAb anchor p gamma hoff hend t v t)) :=
  actualNativeFrameParameter_fderiv x d S hS hAb hPositive anchor D20 p gamma hoff hend
    (actualNativeSpatialBranch x d S p gamma hoff hend t)
    (actualNativeSpatialBranch_projection x d S p gamma hoff hend t) v t w
    (actualNativeSpatialBranch_continuousAt x d S p gamma hoff hend t hg) hg ht
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24.actualLocalCanonicalNativeColumn_fderiv
