import MakeScalar036
import ThreeTest036
import StarSlots036
import RetainedLift
import VerticalPart036
import FlatSourceMatch036
import GradientReading036
import FlatClosedSourceFrame036
import RetainedClosedIntegral
import RetainedEndIntegral
import PhysicalControls
import TargetReading036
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
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 340000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace Knot036.Membrane
open CategoryTheory CategoryTheory.Limits Topology Set Function
open scoped BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass KnotHolonomy.Topology.SingularLoopNaturality
open KnotHolonomy.ProofContracts20261013.Classical
open DifferentialGeometry.Topology
open SourceCapBranchedCarrier SourceActualCapNormalCharts
open SourceCapFiniteLocalNormal SourceCapFiniteRepresentativeLocation SourceCapAngularSphereClass
open SourceCapSmallConePair SourceCapSignedGaussPairing001 SourcePinchedMayerNaturality001
open SourceOriginalCircleTorus001 SourceOriginalRationalTorus001
open SourceIntegralChainQInterface001 SourceOriginalClockProduct001
open SourceOriginalCubeFourClass001 SourceOriginalCubeMayerEvaluation001
open SourceOriginalCubeComplexEvaluation001 SourceAmbientLocalToSphereIso001
open SourceOriginalCubeSphereNormalization001 SourceSquarePositiveClockBoundary001
open SourceCapRawChartPair SourceSphereMembraneCycle001

open SourceCapAngularNormalBox SourceCapSmallRadialBody SourceActualCapSlitSheets SourceCapOriginBall
open KnotHolonomy.Dots.SharedGeometry

private theorem originDenom_pos (v : E4) : 0 < max 1 (4 * ‖v‖) :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

private theorem origin_norm_le (v : E4) : ‖(max 1 (4 * ‖v‖))⁻¹ • v‖ ≤ 1 / 4 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (originDenom_pos v)),
    ← div_eq_inv_mul]
  exact (div_le_iff₀ (originDenom_pos v)).2 (by
    linarith only [le_max_right (1 : ℝ) (4 * ‖v‖)])

def intoOrigin : C(E4, ↥OriginBall) where
  toFun v := ⟨(max 1 (4 * ‖v‖))⁻¹ • v, by
    change (max 1 (4 * ‖v‖))⁻¹ • v ∈ Metric.ball (0 : E4) (1 / 2)
    rw [Metric.mem_ball, dist_zero_right]
    exact (origin_norm_le v).trans_lt (by norm_num)⟩
  continuous_toFun := by
    have hd : Continuous (fun v : E4 => max 1 (4 * ‖v‖)) :=
      continuous_const.max (continuous_const.mul continuous_norm)
    exact ((hd.inv₀ (fun v => (originDenom_pos v).ne')).smul continuous_id).subtype_mk _

theorem intoOrigin_val (v : E4) (h : ‖v‖ < 1 / 4) : (intoOrigin v).val = v := by
  change (max 1 (4 * ‖v‖))⁻¹ • v = v
  have hw : 4 * ‖v‖ ≤ (1 : ℝ) := by linarith
  rw [max_eq_left hw, inv_one, one_smul]

theorem intoOrigin_zero (v : E4) : (intoOrigin v).val = 0 ↔ v = 0 := by
  change (max 1 (4 * ‖v‖))⁻¹ • v = 0 ↔ v = 0
  rw [smul_eq_zero, or_iff_right (inv_ne_zero (originDenom_pos v).ne')]

def shiftFirst : C(unitInterval × (E4 × E4), ↥OriginBall) where
  toFun w := intoOrigin (w.2.1 - (w.1 : ℝ) • w.2.1)
  continuous_toFun := by
    have ha : Continuous (fun w : unitInterval × (E4 × E4) => w.2.1) :=
      continuous_fst.comp continuous_snd
    exact intoOrigin.continuous_toFun.comp
      (ha.sub ((continuous_subtype_val.comp continuous_fst).smul ha))

def shiftSecond : C(unitInterval × (E4 × E4), ↥OriginBall) where
  toFun w := intoOrigin (w.2.2 - (w.1 : ℝ) • w.2.1)
  continuous_toFun := by
    have ha : Continuous (fun w : unitInterval × (E4 × E4) => w.2.1) :=
      continuous_fst.comp continuous_snd
    have hb : Continuous (fun w : unitInterval × (E4 × E4) => w.2.2) :=
      continuous_snd.comp continuous_snd
    exact intoOrigin.continuous_toFun.comp
      (hb.sub ((continuous_subtype_val.comp continuous_fst).smul ha))

theorem shift_ne (s : unitInterval) (a b : E4) (ha : ‖a‖ < 1 / 8) (hb : ‖b‖ < 1 / 8)
    (hne : a ≠ b) : shiftFirst (s,(a,b)) ≠ shiftSecond (s,(a,b)) := by
  have hs : ‖(s : ℝ) • a‖ ≤ ‖a‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg s.property.1]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right s.property.2 (norm_nonneg a)
  have h₁ : ‖a - (s : ℝ) • a‖ < 1 / 4 :=
    (norm_sub_le _ _).trans_lt (by linarith)
  have h₂ : ‖b - (s : ℝ) • a‖ < 1 / 4 :=
    (norm_sub_le _ _).trans_lt (by linarith)
  intro h
  apply hne
  have hv : (intoOrigin (a - (s : ℝ) • a)).val = (intoOrigin (b - (s : ℝ) • a)).val :=
    congrArg (fun u : ↥OriginBall => u.val) h
  rw [intoOrigin_val _ h₁, intoOrigin_val _ h₂] at hv
  exact sub_left_inj.mp hv

end Knot036.Membrane

#print axioms Knot036.Membrane.intoOrigin
#print axioms Knot036.Membrane.intoOrigin_val
#print axioms Knot036.Membrane.intoOrigin_zero
#print axioms Knot036.Membrane.shiftFirst
#print axioms Knot036.Membrane.shiftSecond
#print axioms Knot036.Membrane.shift_ne
