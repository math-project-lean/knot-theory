import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import OutgoingMass
import LeftBackEnergy
import SliceGreen036
import CoordinateSymbol
import AddedMove
import ClosedCoreDiagonal
import PeriodExact036
import PeriodSum036
import PositiveChart036
import RationalAbs036
import TwoLog036
import MiddleSign036
import RationalReps036
import CastRead036
import RawTests036
import ThomSign036
import ChainSupport036
import ConeRegularSite036
import SurfaceMarks036
import TopAdditive036
import FinitePositive036
import CoherentSign036
import LiftIndependence036
import SmallPrism036
import PrismAffine036
import VolumeWitness036
import TestDensity036
import PairRepresentative036
import SquareRead036
import SegmentEdge036
import TestStokes036
import NativeDifferential036
import PolePairs036
import NativeStokes036
import GaussDegree036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 340000
set_option maxRecDepth 20000

namespace Knot036.Membrane

open Topology Set Function
open scoped BigOperators Classical
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapNormalCharts SourceActualCapSlitSheets
open SourceCapFiniteLocalNormal SourceCapFiniteRepresentativeLocation SourceCapAngularSphereClass
open SourceCapOriginBall SourceCapClockwiseDeck

section

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (e f : CapSlitCoverFiber x d n) {p q : CapSurface x} (γ : Path p p) (η : Path q q)

theorem coincidences_finite : (coincidences x d n hn e f γ η).Finite := by
  classical
  letI : Fintype ↥(sharedSheets x d n e f) := Fintype.ofFinite _
  exact Set.finite_def.mpr ⟨Fintype.ofEquiv _ (polePairs x d n hn e f γ η)⟩

theorem pole_sum [Fintype ↥(coincidences x d n hn e f γ η)]
    (F : ↥(coincidences x d n hn e f γ η) → ℚ) (M : Bool → ℚ)
    (hi : Function.Injective (capClockwiseSlitIndex x d n))
    (he : ∀ c : ↥(sharedSheets x d n e f),
      F (polePairs x d n hn e f γ η c) =
        (if c.val.1 = c.val.2 then 1 else -1) * M (!c.val.2)) :
    (∑ w, F w) =
      (if e = f then M false + M true else 0) -
      (if e = capClockwiseSlitIndex x d n f then M true else 0) -
      (if capClockwiseSlitIndex x d n e = f then M false else 0) := by
  classical
  letI : Fintype ↥(sharedSheets x d n e f) := Fintype.ofFinite _
  let S : Finset (Bool × Bool) := Finset.univ.filter (fun c => c ∈ sharedSheets x d n e f)
  let weight : Bool × Bool → ℚ := fun c =>
    (if c.1 = c.2 then 1 else -1) * M (!c.2)
  have hS (c : Bool × Bool) : c ∈ S ↔ c ∈ sharedSheets x d n e f := by
    simp [S]
  have hdiag :
      capClockwiseSlitIndex x d n e = capClockwiseSlitIndex x d n f ↔ e = f :=
    ⟨fun h => hi h, congrArg (capClockwiseSlitIndex x d n)⟩
  calc
    (∑ w, F w) =
        ∑ c : ↥(sharedSheets x d n e f), F (polePairs x d n hn e f γ η c) :=
      (Fintype.sum_equiv (polePairs x d n hn e f γ η) _ F (fun _ => rfl)).symm
    _ = ∑ c : ↥(sharedSheets x d n e f), weight c.val :=
      Finset.sum_congr rfl (fun c _ => he c)
    _ = ∑ c ∈ S, weight c := (Finset.sum_subtype S hS weight).symm
    _ = ∑ c : Bool × Bool, if c ∈ sharedSheets x d n e f then weight c else 0 := by
      simp only [S, Finset.sum_filter]
    _ = _ := by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool]
      simp [weight, sharedSheets, capFiniteBodyIndex, hdiag] <;> split_ifs <;> ring

end

#print axioms coincidences_finite
#print axioms pole_sum

end Knot036.Membrane
