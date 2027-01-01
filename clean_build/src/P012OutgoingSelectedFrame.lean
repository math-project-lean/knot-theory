import P012OutgoingFrame
import P012OutgoingSelected

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original
open Geometry Geometry.GG25Canonical Geometry.GG01 Geometry.GG13 Geometry.GG17
open Geometry.GG25Axis Geometry.GG14 Geometry.GG16 Geometry.GG24Overlap
open Geometry.GG21AdjointConjugation Geometry.GG21PhysicalCoefficient
open Geometry.GG26CanonicalFibre
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261109.SourceFiniteFourier
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.FullContracts20261013.ASDNormalConventions

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S)
  (hPositive : PositiveNormalConvention S) (anchor : Circle)
  (D20 : GG20Data x d S anchor)

section SelectedFrame
variable {x d S hS hAb hPositive anchor D20}
  {T : TruePhysicalFrameChart x d S hS hAb anchor}
  {g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ} {β : ℝ}
  (Q : SelectedOutgoingGG25Match x d n S hS hAb hPositive anchor D20 T g β)

/-- The fixed GG25 coordinate corresponding to the selected original D5
point. Its finite residue is the one retained in Q. -/
def SelectedOutgoingGG25Match.coordinate (q : axisBox T.a Q.radius) :
    axisBox T.a T.A.r :=
  boxIncl Q.leFrame ((physicalFullPositive n (NeZero.pos n))^[Q.residue] q)

theorem SelectedOutgoingGG25Match.physical_posting (q : axisBox T.a Q.radius) :
    T.X.F (boxIncl T.A.le (Q.coordinate q))=Q.window.L (boxIncl Q.leWindow q) :=
  Q.rotationMatch q

/-- Restriction of the original single global physical frame to the same L
that occurs in the native forward/inverse and tensor packet. -/
def SelectedOutgoingGG25Match.actualFrame (q : axisBox T.a Q.radius) :
    V S hS hAb anchor ≃
      actualFullPhysicalFibre x d S hS hAb anchor (Q.window.L (boxIncl Q.leWindow q)) :=
  outgoingFrame x d S hS hAb hPositive anchor D20 (Q.window.L (boxIncl Q.leWindow q))

theorem SelectedOutgoingGG25Match.same_global_physical_frame
    (q : axisBox T.a Q.radius) (v : V S hS hAb anchor) :
    HEq (outgoingFrame x d S hS hAb hPositive anchor D20
      (T.X.F (boxIncl T.A.le (Q.coordinate q))) v) (Q.actualFrame q v) := by
  rw [Q.physical_posting q]
  rfl

/-- Actual coordinate expression of this exact physical frame. The native
divisor and regular fibre readings are certified separately below. -/
def SelectedOutgoingGG25Match.fibreCoordinates (q : axisBox T.a Q.radius) :
    actualFullPhysicalFibre x d S hS hAb anchor (Q.window.L (boxIncl Q.leWindow q)) ≃
      AdjointModel :=
  (Q.actualFrame q).symm.trans
    (fullRealPostingFrame x d S hS hAb anchor T.A (Q.coordinate q)).toEquiv

theorem SelectedOutgoingGG25Match.actual_frame_coordinates
    (q : axisBox T.a Q.radius) (v : V S hS hAb anchor) :
    Q.fibreCoordinates q (Q.actualFrame q v)=
      outgoingLocalColumn x d S hS hAb anchor T v (boxPost (Q.coordinate q)) := by
  simp only [SelectedOutgoingGG25Match.fibreCoordinates,Equiv.trans_apply,
    Equiv.symm_apply_apply]
  rfl

theorem SelectedOutgoingGG25Match.actual_inverse_coordinates
    (q : axisBox T.a Q.radius) (l : AdjointModel) :
    (Q.actualFrame q).symm ((Q.fibreCoordinates q).symm l)=
      (fullRealPostingFrame x d S hS hAb anchor T.A (Q.coordinate q)).symm l := by
  change (Q.actualFrame q).symm ((Q.actualFrame q)
    ((fullRealPostingFrame x d S hS hAb anchor T.A (Q.coordinate q)).symm l)) = _
  exact (Q.actualFrame q).symm_apply_apply _

private theorem physical_clock_fixes_axis {a : axisPlane} {r : ℝ}
    (q : axisBox a r) (axis : q.2.val=0) (j : ℕ) :
    (physicalFullPositive n (NeZero.pos n))^[j] q=q := by
  have once : physicalFullPositive n (NeZero.pos n) q=q := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change SourceActualCapNativeCoverTransition.nativeNormalRotation (SourceFiniteFourier.deckRoot n) q.2.val=q.2.val
      rw [axis]
      exact (GC01.actualNativeRotationLinear _).map_zero
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',ih,once]

theorem SelectedOutgoingGG25Match.coordinate_on_axis
    (q : axisBox T.a Q.radius) (axis : q.2.val=0) :
    (Q.coordinate q).2.val=0 := by
  unfold SelectedOutgoingGG25Match.coordinate
  rw [physical_clock_fixes_axis q axis Q.residue]
  exact axis

private theorem physical_clock_axis_iff {a : axisPlane} {r : ℝ}
    (q : axisBox a r) (j : ℕ) :
    ((physicalFullPositive n (NeZero.pos n))^[j] q).2.val=0 ↔ q.2.val=0 := by
  have once (z : axisBox a r) :
      (physicalFullPositive n (NeZero.pos n) z).2.val=0 ↔ z.2.val=0 := by
    have hn := congrArg norm (GG06.normalDeck_cover n (NeZero.pos n) 1 z.2.val)
    simp only [coverMap_norm,GG06.normalDeck,pow_one] at hn
    change SourceActualCapNativeCoverTransition.nativeNormalRotation (SourceFiniteFourier.deckRoot n) z.2.val=0 ↔ z.2.val=0
    constructor
    · intro hz
      apply norm_eq_zero.mp
      simpa only [hz,norm_zero] using hn.symm
    · intro hz
      rw [hz]
      exact (GC01.actualNativeRotationLinear _).map_zero
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (once _).trans ih

theorem SelectedOutgoingGG25Match.coordinate_axis_iff (q : axisBox T.a Q.radius) :
    (Q.coordinate q).2.val=0 ↔ q.2.val=0 :=
  physical_clock_axis_iff q Q.residue

/-- On the regular stratum the same selected frame is the original retained
bundle fibre read through the original chart fibre isometry. -/
theorem SelectedOutgoingGG25Match.actual_regular_fibre_read
    (q : axisBox T.a Q.radius) (regular : q.2.val≠0) :
    ∃ q' : punctBox (a:=T.a) (R:=T.A.r),
      incDiskBox q'=Q.coordinate q ∧ ∀ v : V S hS hAb anchor,
      HEq (Q.actualFrame q v)
        (((S.atlas.charts T.p).fiberIsometry
          ⟨origPunctPos q',T.X.off_axis (punctResize (T.A.le.trans T.X.le) q')⟩).symm
          (outgoingLocalColumn x d S hS hAb anchor T v (origPunctPos q'))) := by
  have nonzero : (Q.coordinate q).2.val≠0 :=
    fun hz => regular ((Q.coordinate_axis_iff q).mp hz)
  let q' : punctBox (a:=T.a) (R:=T.A.r) :=
    ((Q.coordinate q).1,⟨(Q.coordinate q).2.val,nonzero,(Q.coordinate q).2.property⟩)
  refine ⟨q',rfl,?_⟩
  intro v
  exact outgoing_frame_regular_read x d S hS hAb hPositive anchor D20 T
    (Q.window.L (boxIncl Q.leWindow q)) q' v (Q.physical_posting q)

/-- The original registered branch-fibre readback transported by the already
proved full subtype equality, including the original selected cap component. -/
theorem SelectedOutgoingGG25Match.actual_divisor_fibre_read
    (q : axisBox T.a Q.radius) (axis : q.2.val=0) :
    ∃ u : RegisteredAt x d S hS hAb anchor (Q.window.L (boxIncl Q.leWindow q)),
      ∀ v : V S hS hAb anchor,
      HEq (Q.actualFrame q v)
        (inTrueChart x d S hS hAb anchor (Q.window.L (boxIncl Q.leWindow q)) u
          (outgoingLocalColumn x d S hS hAb anchor T v (boxPost (Q.coordinate q)))) :=
  outgoing_frame_divisor_read x d S hS hAb hPositive anchor D20 T
    (Q.window.L (boxIncl Q.leWindow q)) (Q.coordinate q)
    (Q.coordinate_on_axis q axis) (Q.physical_posting q)

theorem SelectedOutgoingGG25Match.all_tangent_parallel
    (q : axisBox T.a Q.radius) (w : Model 4) (v : V S hS hAb anchor) :
    fderiv ℝ (outgoingLocalColumn x d S hS hAb anchor T v) (boxPost (Q.coordinate q)) w +
      actualReferenceCoverCoefficients S hS T.p (boxPost (Q.coordinate q)) w
        (Q.fibreCoordinates q (Q.actualFrame q v))=0 := by
  rw [Q.actual_frame_coordinates q v]
  exact outgoing_all_tangent_parallel x d S hS hAb anchor T (Q.coordinate q) w v

/-- Finite mixed jets of the original selected physical frame itself in its
certified fixed chart, rather than jets of the reduction projection alone. -/
theorem SelectedOutgoingGG25Match.all_finite_actual_frame_jets
    (m order : ℕ) (post : Model m → axisBox T.a Q.radius)
    (v : Model m → V S hS hAb anchor) (y : Model m) :
    iteratedFDeriv ℝ order
      (fun z => Q.fibreCoordinates (post z) (Q.actualFrame (post z) (v z))) y =
    iteratedFDeriv ℝ order
      (fun z => outgoingLocalColumn x d S hS hAb anchor T (v z)
        (boxPost (Q.coordinate (post z)))) y := by
  apply congrArg (fun F : Model m → AdjointModel => iteratedFDeriv ℝ order F y)
  funext z
  exact Q.actual_frame_coordinates (post z) (v z)

theorem SelectedOutgoingGG25Match.all_finite_actual_inverse_jets
    (m order : ℕ) (post : Model m → axisBox T.a Q.radius)
    (l : Model m → AdjointModel) (y : Model m) :
    iteratedFDeriv ℝ order
      (fun z => (Q.actualFrame (post z)).symm ((Q.fibreCoordinates (post z)).symm (l z))) y =
    iteratedFDeriv ℝ order
      (fun z => (fullRealPostingFrame x d S hS hAb anchor T.A (Q.coordinate (post z))).symm (l z)) y := by
  apply congrArg (fun F : Model m → V S hS hAb anchor => iteratedFDeriv ℝ order F y)
  funext z
  exact Q.actual_inverse_coordinates (post z) (l z)

end SelectedFrame
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.SelectedOutgoingGG25Match.actualFrame
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.SelectedOutgoingGG25Match.actual_divisor_fibre_read
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.SelectedOutgoingGG25Match.all_tangent_parallel
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.SelectedOutgoingGG25Match.all_finite_actual_frame_jets

