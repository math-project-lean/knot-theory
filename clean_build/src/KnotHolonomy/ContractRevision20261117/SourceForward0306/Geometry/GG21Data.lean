import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ActualIntegerBinding
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21GlobalInteger
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWindingWholeKernel
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry EndpointIndexContracts
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Handoff20261011 IntegralSingularLoopClass IntegralHurewiczEquiv IntegralHurewiczBackward
open Geometry Geometry.GG18 Geometry.GG19 Geometry.GG20 Geometry.GG21
open Geometry.GG21ActualRootReadout Geometry.GG21ActualNormalCoefficient
open Geometry.GG21ActualIntegerBinding Geometry.GG21WithinGlobalReturn
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
universe u

namespace GG21Production
variable {K : Representative} {d : KnotHolonomy.Dots.SharedGeometry.ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
def radius : ℝ := postingSize S anchor 1
theorem radius_pos : 0<radius S anchor := postingSize_pos S anchor 1 zero_lt_one
abbrev LoopGroup := ActualLoopGroup S hS hAb anchor (radius S anchor) (radius_pos S anchor)
end GG21Production

/-- The actual outgoing physical root character, with its original end's signed
integer coordinate. Both-end integral Hurewicz is retained, but no both-end
root character or entire attached regular-locus claim is asserted here.
No period, holonomy, winding or calibration conclusion is a field input. -/
structure GG21Data (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hAb : AbelianBoundary S) (hPositive : PositiveNormalConvention S)
    (anchor : Circle) (D20 : GG20Data x d S anchor) where
  abelian : ∀side (b : ExteriorOpen (endKnot (K:=d.representative) side)), AbelianLoopModuleZ b ≃+ ℤ
  abelian_actual : ∀side b, abelian side b=actualEndAbelianLinking x d S anchor D20 side b
  abelian_positive : ∀side b, abelian side b
    ((actualExteriorHurewicz _ b).symm (originalExteriorPositiveMeridianClass _ anchor))=1
  abelian_loop : ∀side b (p : Path b b), abelian side b
    (Additive.ofMul (Abelianization.of (FundamentalGroup.fromPath ⟦p⟧))) = D20.exterior_integer side (loopClassZ p)
  positive_link : actualLoopLinking _ anchor (D20.boundary true)
    (originalPositiveLoop S hS hAb anchor (GG21Production.radius S anchor) (GG21Production.radius_pos S anchor))=1
  rootHolonomy : GG21Production.LoopGroup S hS hAb anchor →* Circle
  root_actual : ∀g, (rootHolonomy g : ℂ)=actualGroupLowerCoefficient S hS hAb anchor
    (GG21Production.radius S anchor) (GG21Production.radius_pos S anchor) g
  root_factor : ∀g, (rootHolonomy g : ℂ)=
    (Geometry.GG17.scalarRotation (-(4*Real.pi*x.omega)))^
      actualBasedLink S hS hAb anchor (GG21Production.radius S anchor) (GG21Production.radius_pos S anchor) (D20.boundary true) g
  whole_operator_kernel : ∀g,
    (actualBasedLink S hS hAb anchor (GG21Production.radius S anchor) (GG21Production.radius_pos S anchor) (D20.boundary true) g : ZMod n)=0 →
    actualNormalizedLoopHom S hS hAb anchor (GG21Production.radius S anchor) (GG21Production.radius_pos S anchor) g=1

namespace GG21Data
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hAb : AbelianBoundary S) (hPositive : PositiveNormalConvention S)
    (anchor : Circle) (D20 : GG20Data x d S anchor)

def ofActual : GG21Data x d S hS hAb hPositive anchor D20 where
  abelian := actualEndAbelianLinking x d S anchor D20
  abelian_actual := fun _ _ => rfl
  abelian_positive := actualEndAbelianLinking_positive x d S anchor D20
  abelian_loop := actualEndAbelianLinking_loop x d S anchor D20
  positive_link := original_positive_loop_integer S hS hAb anchor 1 zero_lt_one hPositive (D20.boundary true)
  rootHolonomy := actualRootCircleHom S hS hAb anchor (GG21Production.radius S anchor) (GG21Production.radius_pos S anchor)
    (D20.boundary true) (original_positive_loop_integer S hS hAb anchor 1 zero_lt_one hPositive (D20.boundary true))
  root_actual := fun _ => rfl
  root_factor := by
    intro g
    rw [actualRootCircleHom_readout,actualPositiveLowerCircle_phase]
  whole_operator_kernel := actualNormalizedLoopHom_link_mod_zero S hS hAb anchor
    (GG21Production.radius S anchor) (GG21Production.radius_pos S anchor) (D20.boundary true)
    (original_positive_loop_integer S hS hAb anchor 1 zero_lt_one hPositive (D20.boundary true))

end GG21Data
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG21Data.ofActual
