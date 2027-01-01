import GP031045ActualClosedDivisor
noncomputable section
set_option autoImplicit false
open Set Function Manifold
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045ReadbackV2
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualTwoCapGluing001 SourceOpenCollarGluing
open SourceActualTwoCapDivisor001
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
local instance (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
universe u

theorem original_physical_divisor_eq_registered
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) :
    quotientPhysicalDivisor x d G = actualTwoCapDivisor x d G := by
  ext z
  constructor
  · rintro ⟨p,hp,rfl⟩
    rcases p with p | p
    · exact Or.inl ⟨p,hp,rfl⟩
    · exact Or.inr ⟨p,hp,rfl⟩
  · rintro (⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩)
    · exact ⟨Sum.inl p,hp,rfl⟩
    · exact ⟨Sum.inr p,hp,rfl⟩

theorem same_registered_D7_axis_surface
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n)
    (D7 : GG07Data x d n S hn) (i : Fin D7.charts.finite.size)
    (z : E4) (hz : z ∈ (D7.charts.chart i).domain) :
    (D7.charts.chart i).projection z ∈ quotientPhysicalDivisor x d S.completion ↔
      z ∈ D7.charts.axis i := by
  rw [original_physical_divisor_eq_registered]
  exact D7.charts.axis_exact i z hz
#print axioms original_physical_divisor_eq_registered
#print axioms same_registered_D7_axis_surface
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045ReadbackV2
