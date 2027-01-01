import P012IncomingFrame
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26Readback

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.P012IncomingFrame
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint
open EndpointIndexContracts ASDCharacteristicNumbers ASDNormalConventions
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (theta : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction) (hAb : AbelianBoundary S)
  (hPos : PositiveNormalConvention S)

include hPos

/-- The signed law uses the existing original GG26 finite action, including
    negative and positive representatives of each finite residue. -/
theorem frame_original_GG26_finite_action
    (s : Completion.Surface d.disk) (k : ℤ)
    (p : IncomingPuncturedCollarParameters x d) (A : AdjointModel) :
    deck_posting x d S (S.atlas.charts s).positive_order k p ▸
      frame x d S hS theta hR hAb (deck x d n k p)
        (GG26.originalFiniteIsometry S.bundle (S.atlas.charts s) (k : ZMod n) A) =
    frame x d S hS theta hR hAb p A := by
  rw [GG26.originalFiniteIsometry_intCast]
  exact frame_signed_deck x d S hS theta hR hAb hPos s k p A

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.P012IncomingFrame
