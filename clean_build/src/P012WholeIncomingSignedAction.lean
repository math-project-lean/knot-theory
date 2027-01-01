import P012WholeGlobalParallelFrame
import P012IncomingNativePointAction

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Topology
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry Geometry.GG25Canonical Geometry.GG01 Geometry.GG02 Geometry.GG13 Geometry.GG17
open Geometry.GG26CanonicalFibre
open Geometry.GG14 Geometry.GG16
open Window812
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ASDNormalConventions

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S)
  (hPositive : PositiveNormalConvention S) (anchor : Circle)
  (D20 : GG20Data x d S anchor)
  (g : ∀ _z : CapFilledCarrier x d n,KnotHolonomy.Dots.SharedGeometry.E4 →L[ℝ] KnotHolonomy.Dots.SharedGeometry.E4 →L[ℝ] ℝ)
  (β : ℝ) (D5 : GG05Data x d n S (NeZero.pos n) g β)
  (hR : ReductionEndCondition S.bundle S.normalReduction)


variable (s : Completion.Surface d.disk) {a : axisPlane} {δ : ℝ}
  {L : C(axisBox a δ,IncomingNativeFilledSeam x d n)}
  (D : P012IncomingAxisFrame x d S hS anchor hR hAb s a δ L)

/-- Actual physical-fibre deck transport, read by the original retained chart
isometries or genuine divisor quotient charts at the two actual native points. -/
def incomingOriginalPhysicalDeck (k : ℤ) (t : Model 4)
    (ht : t∈Metric.ball (a : Model 4) D.radius) :
    P012IncomingFullPhysicalFibre x d S hS anchor hR hAb
      (D.nativePoint x d S hS anchor hR hAb s t ht) ≃
    P012IncomingFullPhysicalFibre x d S hS anchor hR hAb
      (D.nativePoint x d S hS anchor hR hAb s (deckCoordinates n k t) (D.moved k t ht)) :=
  (((D.registration x d S hS anchor hR hAb s t ht).fullPhysicalCoordinates
    x d S hS anchor hR hAb).trans ((S.atlas.charts s).isotropy k).toEquiv).trans
      ((D.registration x d S hS anchor hR hAb s (deckCoordinates n k t) (D.moved k t ht)).fullPhysicalCoordinates
        x d S hS anchor hR hAb).symm

/-- The coordinate readback is the existing original chart isotropy itself. -/
theorem incomingOriginalPhysicalDeck_read (k : ℤ) (t : Model 4)
    (ht : t∈Metric.ball (a : Model 4) D.radius)
    (A : P012IncomingFullPhysicalFibre x d S hS anchor hR hAb
      (D.nativePoint x d S hS anchor hR hAb s t ht)) :
    (D.registration x d S hS anchor hR hAb s (deckCoordinates n k t) (D.moved k t ht)).fullPhysicalCoordinates
      x d S hS anchor hR hAb
      (incomingOriginalPhysicalDeck x d S hS hAb anchor hR s D k t ht A) =
    (S.atlas.charts s).isotropy k
      ((D.registration x d S hS anchor hR hAb s t ht).fullPhysicalCoordinates
        x d S hS anchor hR hAb A) := by
  simp only [incomingOriginalPhysicalDeck,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

theorem incomingOriginalPhysicalDeck_inverse (k : ℤ) (t : Model 4)
    (ht : t∈Metric.ball (a : Model 4) D.radius)
    (A : P012IncomingFullPhysicalFibre x d S hS anchor hR hAb
      (D.nativePoint x d S hS anchor hR hAb s t ht)) :
    (incomingOriginalPhysicalDeck x d S hS hAb anchor hR s D k t ht).symm
      (incomingOriginalPhysicalDeck x d S hS hAb anchor hR s D k t ht A) = A :=
  Equiv.symm_apply_apply _ _

theorem incomingOriginalPhysicalDeck_right_inverse (k : ℤ) (t : Model 4)
    (ht : t∈Metric.ball (a : Model 4) D.radius)
    (A : P012IncomingFullPhysicalFibre x d S hS anchor hR hAb
      (D.nativePoint x d S hS anchor hR hAb s (deckCoordinates n k t) (D.moved k t ht))) :
    incomingOriginalPhysicalDeck x d S hS hAb anchor hR s D k t ht
      ((incomingOriginalPhysicalDeck x d S hS hAb anchor hR s D k t ht).symm A) = A :=
  Equiv.apply_symm_apply _ _

/-- Signed deck preserves the original D5 beta bound because it preserves the
literal physical clock, not a rescaled or reselected parameter. -/
theorem incomingOriginalPhysicalDeck_below (k : ℤ) (t : Model 4)
    (ht : t∈Metric.ball (a : Model 4) D.radius)
    (below : (D.nativePoint x d S hS anchor hR hAb s t ht).val.1.2.val<β) :
    (D.nativePoint x d S hS anchor hR hAb s (deckCoordinates n k t) (D.moved k t ht)).val.1.2.val<β := by
  rw [D.nativePoint_signed_clock x d S hS anchor hR hAb s k t ht]
  exact below

/-- The actual whole GG27 body is signed-natural in the actual physical
fibres, through the divisor, for the already fixed original GG26 action. -/
theorem GG27WholeOriginalFrame_incoming_physical_signed_naturality
    (k : ℤ) (t : Model 4) (ht : t∈Metric.ball (a : Model 4) D.radius)
    (below : (D.nativePoint x d S hS anchor hR hAb s t ht).val.1.2.val<β)
    (v : V S hS hAb anchor) :
    GG27WholeOriginalFrame x d S hS hAb hPositive anchor D20 g β D5 hR
      (.inl ⟨D.nativePoint x d S hS anchor hR hAb s (deckCoordinates n k t) (D.moved k t ht),
        incomingOriginalPhysicalDeck_below x d S hS hAb anchor β hR s D k t ht below⟩)
      (Additive.toMul ((GG26Data.ofActual x d S hS hAb hPositive anchor D20).action (k : ZMod n)) v) =
    incomingOriginalPhysicalDeck x d S hS hAb anchor hR s D k t ht
      (GG27WholeOriginalFrame x d S hS hAb hPositive anchor D20 g β D5 hR
        (.inl ⟨D.nativePoint x d S hS anchor hR hAb s t ht,below⟩) v) := by
  apply ((D.registration x d S hS anchor hR hAb s (deckCoordinates n k t) (D.moved k t ht)).fullPhysicalCoordinates
    x d S hS anchor hR hAb).injective
  rw [GG27WholeOriginalFrame_incoming_original_X,
    incomingOriginalPhysicalDeck_read,GG27WholeOriginalFrame_incoming_original_X]
  exact GG27WholeOriginalFrame_incoming_actual_signed_action x d S hS hAb hPositive anchor
    D20 hR s D k t ht v

/-- The same theorem's two fibres lie over these exact complete original
subtypes. This links the physical naturality to the actual native deck map. -/
theorem GG27WholeOriginalFrame_incoming_signed_full_point
    (k : ℤ) (t : Model 4) (ht : t∈Metric.ball (a : Model 4) D.radius) :
    D.nativePoint x d S hS anchor hR hAb s (deckCoordinates n k t) (D.moved k t ht) =
      D.originalNativeSignedDeck x d S hS anchor hR hAb s k t ht :=
  D.nativePoint_signed_deck x d S hS anchor hR hAb s k t ht

theorem GG27WholeOriginalFrame_incoming_signed_same_clock
    (k : ℤ) (t : Model 4) (ht : t∈Metric.ball (a : Model 4) D.radius) :
    (D.nativePoint x d S hS anchor hR hAb s (deckCoordinates n k t) (D.moved k t ht)).val.1.2 =
      (D.nativePoint x d S hS anchor hR hAb s t ht).val.1.2 :=
  D.nativePoint_signed_clock x d S hS anchor hR hAb s k t ht

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.incomingOriginalPhysicalDeck

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.GG27WholeOriginalFrame_incoming_physical_signed_naturality

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.GG27WholeOriginalFrame_incoming_signed_full_point

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.GG27WholeOriginalFrame_incoming_signed_same_clock
