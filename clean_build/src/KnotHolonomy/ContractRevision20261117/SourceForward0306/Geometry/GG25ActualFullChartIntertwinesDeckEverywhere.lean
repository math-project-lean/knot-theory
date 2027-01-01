import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25TruePhysicalPostingSaturatedByEveryClock
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25TruePostingDensityAndFrameContinuity
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06OriginalNormalRotationAction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry Geometry.GG01
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceActualIncomingAttachment001
open GG25Canonical GP01 GG13 GG22 GG24

open GG17 GG13CoverNative SourceCapBranchedTopology SourceNativeDiskPositiveLift
open SourceNativeNormalRadial SourceActualCapNativeCoverTransition
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover
open SourceActualSeifertCap SourceActualCapCyclicCover SourceActualCapPositiveDeck
open SourceActualCapNormalCharts SourceActualCapLocalNativeTube SourceActualCapContractibleCharts
open ASDNormalConventions
universe u
namespace Geometry.GG25Canonical
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions) (hPositive : PositiveNormalConvention S)


open GG14 GG16 GG25Axis ASDSectors
variable (hAb : AbelianBoundary S)

open SourceFiniteFourier
def physicalFullPositive (n : ℕ) (hn : 0<n) {a : axisPlane} {r : ℝ} (q : axisBox a r) : axisBox a r :=
  (q.1,⟨nativeNormalRotation (deckRoot n) q.2.val,by
    have eq := congrArg norm (GG06.normalDeck_cover n hn 1 q.2.val)
    simp only [coverMap_norm,GG06.normalDeck,pow_one] at eq
    exact eq ▸ q.2.property⟩)
theorem physicalFullPositive_cont {a : axisPlane} {r : ℝ} :
    Continuous (physicalFullPositive n hn (a:=a) (r:=r)) :=
  continuous_fst.prodMk (((GC01.actualNativeRotationLinear _).continuous.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
theorem true_full_posting_intertwines_every_deck_at_every_point [NeZero n] (p : Completion.Surface d.disk) (a : axisPlane)
    (P : FullClockedPosting x d n (NeZero.pos n) S p a) {r : ℝ} (le : r≤P.r) (k : ℕ) (q : axisBox a r) :
    P.F (boxIncl le ((physicalFullPositive n (NeZero.pos n))^[k] q))=
      (actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n))^[k] (P.F (boxIncl le q)) := by
  letI : T2Space (CapFilledCarrier x d n) := SourceCapFilledHausdorff.capFilled_t2Space x d n
  let f := P.F ∘ boxIncl (a:=a) le
  let D := actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n)
  let R := physicalFullPositive n (NeZero.pos n) (a:=a) (r:=r)
  have cf : Continuous f := P.F.continuous.comp (boxIncl_cont le)
  have eq : f ∘ R = D ∘ f := true_normal_puncture_dense.equalizer
    (cf.comp (physicalFullPositive_cont n (NeZero.pos n))) (D.continuous.comp cf) (funext (fun z=>actual_posting_rotated_clock x d n S p a P le z))
  have sem : Semiconj f R D := congrFun eq
  exact sem.iterate_right k q
#print axioms true_full_posting_intertwines_every_deck_at_every_point
end Geometry.GG25Canonical
end KnotHolonomy.ContractRevision20261117.SourceForward0306
