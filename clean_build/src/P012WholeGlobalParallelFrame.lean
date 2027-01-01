import P012IncomingFullPhysicalFrame
import P012GlobalParallelFrame
import P012OutgoingSmoothJets
import P012OutgoingSelectedFrame
import P012IncomingActualAction

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Topology
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original
open Geometry Geometry.GG25Canonical Geometry.GG01 Geometry.GG02 Geometry.GG13 Geometry.GG17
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
  (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
  (β : ℝ) (D5 : GG05Data x d n S (NeZero.pos n) g β)
  (hR : ReductionEndCondition S.bundle S.normalReduction)

/-- Both original enlarged collars. The incoming clock bound is exactly the
one supplied to the already fixed D5. Outgoing uses the original full GG25
physical collar. Each domain includes its divisor. -/
abbrev OriginalFullTwoCollarPoint :=
  P012OriginalIncomingFullCollar x d n β ⊕ ActualOutgoingFilledSeam x d n

/-- Literal original regular bundle fibres and genuine native branch fibres,
with their original retained/cap point maps. -/
def originalFullTwoCollarFibre (z : OriginalFullTwoCollarPoint x d β (n:=n)) : Type _ :=
  match z with
  | .inl p => P012IncomingFullPhysicalFibre x d S hS anchor hR hAb p.val
  | .inr q => actualFullPhysicalFibre x d S hS hAb anchor q

/-- The full original GG27 body. All early data and the common anchor remain
fixed. The late hR supplies the incoming comparison without changing D5's
selected lift, clock, original reference connection, initial value or rate. -/
def GG27WholeOriginalFrame (z : OriginalFullTwoCollarPoint x d β (n:=n)) :
    V S hS hAb anchor ≃ originalFullTwoCollarFibre x d S hS hAb anchor β hR z :=
  match z with
  | .inl p => (initialFrame S hS hAb anchor).symm.toEquiv.trans
      (P012IncomingFullFrame x d S hS anchor hR hAb (NeZero.pos n)
        hPositive g β D5 p.val p.property)
  | .inr q => (GG25Data.ofActual x d S hS hAb hPositive anchor D20).frame q

theorem GG27WholeOriginalFrame_incoming (p : P012OriginalIncomingFullCollar x d n β)
    (v : V S hS hAb anchor) :
    GG27WholeOriginalFrame x d S hS hAb hPositive anchor D20 g β D5 hR (.inl p) v =
      P012IncomingFullFrame x d S hS anchor hR hAb (NeZero.pos n)
        hPositive g β D5 p.val p.property ((initialFrame S hS hAb anchor).symm v) := rfl

theorem GG27WholeOriginalFrame_outgoing (q : ActualOutgoingFilledSeam x d n)
    (v : V S hS hAb anchor) :
    GG27WholeOriginalFrame x d S hS hAb hPositive anchor D20 g β D5 hR (.inr q) v =
      (GG25Data.ofActual x d S hS hAb hPositive anchor D20).frame q v := rfl

/-- The whole frame preserves the actual incoming physical metric, including
the quotient of original native fibres at the divisor. -/
theorem GG27WholeOriginalFrame_incoming_physical_isometry
    (p : P012OriginalIncomingFullCollar x d n β) (v w : V S hS hAb anchor) :
    P012IncomingFullPhysicalInner x d S hS anchor hR hAb p.val
      (GG27WholeOriginalFrame x d S hS hAb hPositive anchor D20 g β D5 hR (.inl p) v)
      (GG27WholeOriginalFrame x d S hS hAb hPositive anchor D20 g β D5 hR (.inl p) w)=
      inner ℝ v w := by
  rw [GG27WholeOriginalFrame_incoming,GG27WholeOriginalFrame_incoming,
    P012IncomingFullFrame_preserves_physical_metric]
  exact (initialFrame S hS hAb anchor).symm.inner_map_map v w

theorem GG27WholeOriginalFrame_inverse (z : OriginalFullTwoCollarPoint x d β (n:=n))
    (v : V S hS hAb anchor) :
    (GG27WholeOriginalFrame x d S hS hAb hPositive anchor D20 g β D5 hR z).symm
      (GG27WholeOriginalFrame x d S hS hAb hPositive anchor D20 g β D5 hR z v)=v :=
  (GG27WholeOriginalFrame x d S hS hAb hPositive anchor D20 g β D5 hR z).symm_apply_apply v

theorem GG27WholeOriginalFrame_right_inverse (z : OriginalFullTwoCollarPoint x d β (n:=n))
    (v : originalFullTwoCollarFibre x d S hS hAb anchor β hR z) :
    GG27WholeOriginalFrame x d S hS hAb hPositive anchor D20 g β D5 hR z
      ((GG27WholeOriginalFrame x d S hS hAb hPositive anchor D20 g β D5 hR z).symm v)=v :=
  (GG27WholeOriginalFrame x d S hS hAb hPositive anchor D20 g β D5 hR z).apply_symm_apply v

section ActualIncomingRead
variable (s : Completion.Surface d.disk) {a : axisPlane} {δ : ℝ}
  {L : C(axisBox a δ,IncomingNativeFilledSeam x d n)}
  (D : P012IncomingAxisFrame x d S hS anchor hR hAb s a δ L)

/-- The whole GG27 frame reads as the original smooth X in every retained
same-L incoming native chart, on both the regular and divisor strata. -/
theorem GG27WholeOriginalFrame_incoming_original_X
    (t : Model 4) (ht : t∈Metric.ball (a : Model 4) D.radius)
    (below : (D.nativePoint x d S hS anchor hR hAb s t ht).val.1.2.val<β)
    (v : V S hS hAb anchor) :
    (D.registration x d S hS anchor hR hAb s t ht).fullPhysicalCoordinates
      x d S hS anchor hR hAb
      (GG27WholeOriginalFrame x d S hS hAb hPositive anchor D20 g β D5 hR
        (.inl ⟨D.nativePoint x d S hS anchor hR hAb s t ht,below⟩) v) =
    D.X t ((initialFrame S hS hAb anchor).symm v) :=
  D.full_physical_frame_original_X x d S hS anchor hR hAb s (NeZero.pos n)
    hPositive g β D5 t ht below _

/-- All original real tangent directions for the actual whole frame,
with the original reference connection as coefficient. -/
theorem GG27WholeOriginalFrame_incoming_all_slots
    (t : Model 4) (ht : t∈Metric.ball (a : Model 4) D.radius)
    (below : (D.nativePoint x d S hS anchor hR hAb s t ht).val.1.2.val<β)
    (w : Model 4) (v : V S hS hAb anchor) :
    fderiv ℝ (fun z => D.X z ((initialFrame S hS hAb anchor).symm v)) t w +
    referenceCoverCoefficients S hS s t w
      ((D.registration x d S hS anchor hR hAb s t ht).fullPhysicalCoordinates
        x d S hS anchor hR hAb
        (GG27WholeOriginalFrame x d S hS hAb hPositive anchor D20 g β D5 hR
          (.inl ⟨D.nativePoint x d S hS anchor hR hAb s t ht,below⟩) v))=0 := by
  rw [GG27WholeOriginalFrame_incoming_original_X]
  exact D.referencePDE t ht w _

/-- Through-axis signed naturality uses the actual GG26 action on the same
initial fibre, after the fixed original anchor identification. -/
theorem GG27WholeOriginalFrame_incoming_actual_signed_action
    (k : ℤ) (t : Model 4) (ht : t∈Metric.ball (a : Model 4) D.radius)
    (v : V S hS hAb anchor) :
    D.X (deckCoordinates n k t)
      ((initialFrame S hS hAb anchor).symm
        (Additive.toMul ((GG26Data.ofActual x d S hS hAb hPositive anchor D20).action
          (k : ZMod n)) v)) =
    (S.atlas.charts s).isotropy k (D.X t ((initialFrame S hS hAb anchor).symm v)) := by
  rw [incoming_reads_actual_GG26_action x d S hS hAb hPositive anchor D20 hR s k (D.Q t) v]
  exact D.signed k t ht _
end ActualIncomingRead

section ActualOutgoingRead
variable {T : TruePhysicalFrameChart x d S hS hAb anchor}
  (Q : SelectedOutgoingGG25Match x d n S hS hAb hPositive anchor D20 T g β)

/-- The outgoing restriction of this whole body is the same selected
physical frame used by the literal native cap/retained packet. -/
theorem GG27WholeOriginalFrame_outgoing_selected
    (q : axisBox T.a Q.radius) (v : V S hS hAb anchor) :
    GG27WholeOriginalFrame x d S hS hAb hPositive anchor D20 g β D5 hR
      (.inr (Q.window.L (boxIncl Q.leWindow q))) v=Q.actualFrame q v := rfl

/-- Every real tangent direction of the actual whole outgoing frame uses
the original reference connection and its certified physical fibre reading. -/
theorem GG27WholeOriginalFrame_outgoing_all_slots
    (q : axisBox T.a Q.radius) (w : Model 4) (v : V S hS hAb anchor) :
    fderiv ℝ (outgoingLocalColumn x d S hS hAb anchor T v) (boxPost (Q.coordinate q)) w +
      actualReferenceCoverCoefficients S hS T.p (boxPost (Q.coordinate q)) w
        (Q.fibreCoordinates q
          (GG27WholeOriginalFrame x d S hS hAb hPositive anchor D20 g β D5 hR
            (.inr (Q.window.L (boxIncl Q.leWindow q))) v))=0 :=
  Q.all_tangent_parallel q w v

/-- The original outgoing chart fibre metric is preserved by the same
whole frame, both on the regular stratum and at the original divisor. -/
theorem GG27WholeOriginalFrame_outgoing_physical_isometry
    (q : axisBox T.a Q.radius) (v w : V S hS hAb anchor) :
    inner ℝ (Q.fibreCoordinates q
      (GG27WholeOriginalFrame x d S hS hAb hPositive anchor D20 g β D5 hR
        (.inr (Q.window.L (boxIncl Q.leWindow q))) v))
      (Q.fibreCoordinates q
        (GG27WholeOriginalFrame x d S hS hAb hPositive anchor D20 g β D5 hR
          (.inr (Q.window.L (boxIncl Q.leWindow q))) w))=inner ℝ v w := by
  rw [GG27WholeOriginalFrame_outgoing_selected,GG27WholeOriginalFrame_outgoing_selected,
    Q.actual_frame_coordinates,Q.actual_frame_coordinates]
  exact outgoing_local_isometry x d S hS hAb hPositive anchor D20 T (Q.coordinate q) v w
end ActualOutgoingRead

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.GG27WholeOriginalFrame
