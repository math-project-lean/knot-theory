import FiniteBranch036
import ProjectedHomotopy036
import NeutralStrip036
import SC25RationalImageCycle
import OX07OrdinaryDRReadback
import OX07NativeComparison
import OX07FirstIntegration
import SC25BoundaryClockGerm
import SC25PositiveScalarLocal
import SC25CenteredCubeGeometry
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.CT03
import CutAtlas036
import KernelCount036
import RestoreCore036
import PointPDE036
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.CT07
import SmoothHarmonic036
import ChartConeLift036
import FlatTargetPosting036
import FlatPostedDerivative036
import RetainedLift
import FlatSourceMatch036
import FlatClosedSourceFrame036
import RetainedClosedIntegral
import RetainedEndIntegral
import PhysicalControls
import OriginalSamples
import RightCapTarget
import ReverseCapBound
import CapSamples
import RankTurn
import ClosedTargetFrame
import IncomingWeighted
import IncomingProjected
import OutgoingProjected
import OutgoingWeighted
import BothSlices
import AddedData
import FlatClosedTargetFrame036
import FlatBothSlices036
import CapTangentSquare
import OrdinaryProjected
import OutgoingCentre
import FlatSlots
import IncomingSlots
import OutgoingZone
import OutgoingSlots
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial ContDiff
namespace Knot036.Pairing
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open SC20Actual AD01Reentry1013 AD01Reentry1014 AD02Reentry1015 AD03Reentry1023 P009Relative
open Knot036.Chains OX07 SC24 SC22R1 SC25
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261110.SourceOriginalRationalAWCap001
open DifferentialGeometry.Topology
open scoped Manifold
open P040DG11 P040OriginalX DG01.RationalCap
local instance (X : SSet.{0}) (i : ℕ) : AddCommGroup (SC20Actual.Cochain X i) :=
  inferInstanceAs (AddCommGroup (((X.chainComplex rationalCoeff).X i) ⟶ complexCoeff))

abbrev Cx (S : SSet.{0}) := S.chainComplex rationalCoeff
abbrev HC (S : SSet.{0}) (n : ℕ) := ↥((Cx S).homology n)
abbrev CC (S : SSet.{0}) (n : ℕ) := ↥((Cx S).X n)
abbrev Cs (S : SSet.{0}) (n : ℕ) := SC20Actual.Cochain S n
abbrev Cycle (S : SSet.{0}) (n : ℕ) := ↥((Cx S).cycles n)
abbrev ClosedC {S : SSet.{0}} {n : ℕ} (a : Cs S n) : Prop :=
  (Cx S).d (n+1) n ≫ a = 0

variable {S : SSet.{0}} {n : ℕ}
def period (a : Cs S n) (ha : ClosedC (S:=S) (n:=n) a) : HC S n →ₗ[ℚ] ℂ :=
  (cocycleEvaluation (C:=Cx S) (V:=complexCoeff) n a ha).hom

theorem period_read (a : Cs S n) (ha : ClosedC a) (z : Cycle S n) :
    period a ha (((Cx S).homologyπ n).hom z) =
      a.hom (((Cx S).iCycles n).hom z) :=
  cocycleEvaluation_π (C:=Cx S) (V:=complexCoeff) n a ha z

theorem aw_closed (a b : Cs S 2) (ha : ClosedC a) (hb : ClosedC b) :
    ClosedC (S:=S) (n:=4) (awCup S 2 2 a b) :=
  finiteCup_closed S 2 2 a b ha hb

theorem aw_top (a b : Cs S 2) : topAbsoluteCup S 2 a b = awCup S 2 2 a b := by
  apply SC28ComplexPairing.cochain_ext_simplex _ 4
  intro s
  exact (topAbsoluteCup_simplex S 2 a b s).trans (awCup_simplex S 2 2 a b s).symm

def castRat : DG01.coeff ⟶ complexCoeff := ModuleCat.ofHom
  (show ULift.{0} ℚ →ₗ[ℚ] ℂ from {
    toFun := fun x => (x.down:ℂ)
    map_add' := fun x y => by change ((↑(x.down+y.down):ℂ)) = _; rw [Rat.cast_add]
    map_smul' := fun r x => by change ((↑(r*x.down):ℂ)) = r • (↑x.down:ℂ); rw [Rat.cast_mul, Rat.smul_def] })

def fromRat (a : (Cx S).X n ⟶ DG01.coeff) : Cs S n := a ≫ castRat

theorem fromRat_read (a : (Cx S).X n ⟶ DG01.coeff) (x : CC S n) :
    (fromRat (S:=S) (n:=n) a).hom x = ((a.hom x).down : ℂ) := rfl

theorem fromRat_closed (a : (Cx S).X n ⟶ DG01.coeff) (ha : (Cx S).d (n+1) n ≫ a = 0) :
    ClosedC (S:=S) (n:=n) (fromRat (S:=S) (n:=n) a) := by
  unfold ClosedC fromRat
  rw [← Category.assoc,ha,zero_comp]

#print axioms Cx
#print axioms HC
#print axioms CC
#print axioms Cs
#print axioms Cycle
#print axioms ClosedC
#print axioms period
#print axioms period_read
#print axioms aw_closed
#print axioms aw_top
#print axioms castRat
#print axioms fromRat
#print axioms fromRat_read
#print axioms fromRat_closed
end Knot036.Pairing
end
