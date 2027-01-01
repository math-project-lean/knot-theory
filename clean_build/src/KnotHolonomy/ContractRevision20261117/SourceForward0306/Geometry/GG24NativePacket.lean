import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24CanonicalFrameLaws
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24ConsumerGG25
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint EndpointIndexContracts
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open Geometry Geometry.GG24 GG20 GG22 GG26CanonicalFibre GG21PhysicalCoefficient GG13
universe u
structure GG24NativePacket (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hAb : AbelianBoundary S) (anchor : Circle) where
  native_smooth : ∀(p : Completion.Surface d.disk)(U : Set (Model 4))(hU : IsOpen U)
    (z0 : Model 4)(hz0 : z0∈U)
    (hoffU : U⊆OffAxisSource (G:=S.completion) n (S.atlas.charts p).chart)
    (hendU : ∀z : U,(coverPoint n (S.atlas.charts p).chart ⟨z.val,hoffU z.property⟩).val∈actualEndOpen S.completion true)
    (v : V S hS hAb anchor),
    ContDiffOn ℝ ∞ (actualNativeCoordinateColumn x d S hS hAb anchor p U z0 hz0 hoffU hendU v)
      (actualNativeCoordinateDomain x d S p U z0 hz0 hoffU hendU)
  native_parallel : ∀(p : Completion.Surface d.disk)(U : Set (Model 4))(hU : IsOpen U)
    (z0 : Model 4)(hz0 : z0∈U)
    (hoffU : U⊆OffAxisSource (G:=S.completion) n (S.atlas.charts p).chart)
    (hendU : ∀z : U,(coverPoint n (S.atlas.charts p).chart ⟨z.val,hoffU z.property⟩).val∈actualEndOpen S.completion true)
    (v : V S hS hAb anchor)(z w : Model 4)
    (hz : z∈actualNativeCoordinateDomain x d S p U z0 hz0 hoffU hendU),
    1<actualAttachedTime d.disk (coverPoint n (S.atlas.charts p).chart ⟨z,hoffU hz.1⟩).val →
    fderiv ℝ (actualNativeCoordinateColumn x d S hS hAb anchor p U z0 hz0 hoffU hendU v) z w+
      actualReferenceCoverCoefficients S hS p z w
        (actualNativeCoordinateColumn x d S hS hAb anchor p U z0 hz0 hoffU hendU v z)=0

namespace GG24NativePacket
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (hPositive : PositiveNormalConvention S)
  (anchor : Circle) (D20 : GG20Data x d S anchor)

def ofActual : GG24NativePacket x d S hS hAb anchor where
  native_smooth := actualNativeCoordinateColumn_smoothOn x d S hS hAb hPositive anchor D20
  native_parallel := actualNativeCoordinateColumn_native_equation x d S hS hAb hPositive anchor D20
end GG24NativePacket
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG24NativePacket.ofActual
