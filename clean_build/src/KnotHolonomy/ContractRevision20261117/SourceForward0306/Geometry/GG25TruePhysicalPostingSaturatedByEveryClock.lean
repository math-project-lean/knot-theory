import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG05OutgoingActualInverseChart
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25GenuineSignedFullChartData
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ActualFullChartShrinkToFlatBox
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

/-- The already selected full posting uses the literal positive clock on every shrunken regular box, not just at the normalization seed. -/
theorem actual_posting_rotated_clock [NeZero n] (p : Completion.Surface d.disk) (a : axisPlane)
    (P : FullClockedPosting x d n (NeZero.pos n) S p a) {r : ℝ} (le : r≤P.r)
    (q : punctBox (a:=a) (R:=r)) :
    P.F (boxIncl le (incDiskBox (origPositive n q))) =
      actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n) (P.F (boxIncl le (incDiskBox q))) := by
  apply (GG02.outgoingSeamToFull_open x d (n:=n)).injective; apply Subtype.ext
  have e := P.clock (punctResize (le.trans P.le) q)
  have eq1 := P.agrees (punctResize le (origPositive n q))
  have eq2 := P.agrees (punctResize le q)
  change (P.F (incDiskBox (punctResize le (origPositive n q)))).val.2=
    actualFullCapPositiveDeckHomeomorph x d n (NeZero.pos n) (P.F (incDiskBox (punctResize le q))).val.2
  rw [eq1,eq2]; exact e
theorem actual_posting_rotated_entire_orbit [NeZero n] (p : Completion.Surface d.disk) (a : axisPlane)
    (P : FullClockedPosting x d n (NeZero.pos n) S p a) {r : ℝ} (le : r≤P.r)
    (q : punctBox (a:=a) (R:=r)) (k : ℕ) :
    P.F (boxIncl le (incDiskBox ((origPositive n)^[k] q))) =
      (actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n))^[k] (P.F (boxIncl le (incDiskBox q))) := by
  let F := fun z : punctBox (a:=a) (R:=r)=>P.F (boxIncl le (incDiskBox z))
  have sc : Semiconj F (origPositive n) (actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n)) :=
    actual_posting_rotated_clock x d n S p a P le
  exact sc.iterate_right k q
#print axioms actual_posting_rotated_clock
#print axioms actual_posting_rotated_entire_orbit
end Geometry.GG25Canonical
end KnotHolonomy.ContractRevision20261117.SourceForward0306
