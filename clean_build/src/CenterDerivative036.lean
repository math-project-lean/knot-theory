import ChartPropagation036
import TransferGraph
import TailEntry
import WeightedMass
import SevenErrors
import TwoEndTests
import ChartGradient
import JetRepresentation
import Synthesis
import SectorFinitePart
import SlotMove
import SquareBound
import SquareContinuous
import NaturalLine
import CoreArrow
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08OriginalSigmaEveryComponentSeed
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08IncomingPlanePhysicalOrientation
import PostedInputs
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.TE09
import NativeSites036
import CalibratedInverse
import DeckCollapse
import FrameOutput
import OrderedPhysicalPair
import TargetPhysicalPair
import CovariantDeck036
import NativeBlend
import LocalChange
import PhysicalSlice
import SignedChart
import GridIsometry
import SaturatedSets
import LocalCoefficient
import SeriesSector
import SeriesDiagonal
import CoupledConjugate
import SpinProperties
import MetricSymbol
import RecoverParallel036
import SymbolTransport036
import TravelRay036
import CenterPiece036
import AxisMoments036
import SheetPartition036
import P043WeightedCapCylinderMatching
import PositiveZero036
import GlueSurface036
import P043WeightedCompactCapGeometry
import ActualSourcePieces036
import FamilyTurns036
import SheetFrame036
import SplitAction036
import SourceHue036
import ReferenceCount
import KadFrame
import ColourDirection
import LocalCurvature
import EraseColour
import BlockTwist
import OriginalTargetTail
import GermFrame036
import SpinValue036
import SpinTriangle036
import AxisPlane036
import AxisEnvelope036
import ActualResidual036
import CartanAngles036
import ColourModelAction036
import OrientationScalar036
import SelectedSign036
import PlaneClass036
import RestrictedAxis036
import ConeNear036
import NativeRotation036
import SplitDerivatives036
import SpinTurns036
import RecoverAlternating
import CoarseParity036
import SourcePosting
import TargetPosting
import ConeChange036
import IncomingPositive036
import FiniteCoordinates036
import WeightChart
import NativePairNorm
import CoarseGerm036
import PhasePower036
import PlainOff
import SiteAnchor036
import MixedPanel
import K036SourceInverse
import PanelAlgebra
import PulseTube
import CylinderTravelEscape
import WaveFamily
import IntegralIndex
import K036SourceAllOrders
import K036IncomingDeep
import K036IncomingField
import OriginalRestriction
import RetainedPairNorm

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2640000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


set_option synthInstance.maxHeartbeats 380000
set_option maxRecDepth 10500

open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceActualCapNormalCharts SourceActualCapInteriorModel
open SourceCapFullDiskTransition SourceCapFilledProjectionNeighborhood SourceActualCapLocalNativeTube
open KnotHolonomy.ContractRevision20261110
open KnotHolonomy.Dots.SharedGeometry
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.Repair809

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)


open Geometry.GG02.FieldTransport809 Geometry.GG02.NormalizedFamily809
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)


open Manifold
open scoped Manifold
open KnotHolonomy.ContractRevision20261110 SourceOpenInclusionSmooth001
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
local notation "I₄" => 𝓘(ℝ,Plane)

open SourceActualTwoCapGluing001 SourceActualCapAttachment SourceOpenCollarGluing
open SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001
open Geometry.GG02.OriginalWeight809 Geometry.GG02.OriginalFrame809 Geometry.GG02.Reentry983
open Geometry.GG06.Rescue809 Geometry.GG02.OutgoingFields809
open SourceActualCapInteriorMembership SourceCapFilledTubeDiffeomorph SourceCapNativeTubeDiffeomorph
open SourceCapFullModelDiffeomorph
local notation "X₀" => ActualTwoCapAttachment x d S.completion
local notation "gp" => GP031044Record.buildGP01 x d S.completion
local notation "lift0" => PartialDiffeomorph I₄ I₄ Plane (X₀) ∞
local instance : TopologicalSpace (X₀) := Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : ChartedSpace Plane (X₀) := GP031066SharedAtlas.actualPieceChartedSpace x d S.completion
local instance : IsManifold I₄ ∞ (X₀) := by
  k036_done GP031046.actual_original_ordinary_manifold x d n S

open SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001
open SourceActualIncomingAttachment001 SourceActualIncomingAttachmentSmooth001
open SourceActualIncomingMetricWindows001 SourceOpenCollarGluing
open SourceActualCapAttachment SourceOpenInclusionSmooth001 Geometry.GG02.Reentry983
open Geometry.GG06.Rescue809
local notation "oi" => GP031045V2.incomingInclusion x d S.completion

private theorem incoming_inclusion_smooth :
    ContMDiff I₄ I₄ ∞ (oi) := by
  let D := GP031046.incomingPieceDiffeomorph x d S.completion (gp)
  exact (contMDiff_subtype_val (I := I₄)
    (U := GP031046.pieceImage (GP031045V2.incomingInclusion_open x d S.completion))).comp D.contMDiff

theorem incoming_diff_bijective :
    Function.Bijective (show TangentMat from mfderiv I₄ I₄ (oi) incoming_center) := by
  let D := GP031046.incomingPieceDiffeomorph x d S.completion (gp)
  exact GP041071.openPiece_mfderiv_bijective
    (GP031045V2.incomingInclusion_open x d S.completion) D (fun _ => rfl) incoming_center

private theorem incoming_center_germ (q : incomingCapBall)
    (hu : axisBase 0 ∈ (Incoming809.incoming949Chart x d n S hn q).domain)
    (e : lift0) (he : anchored n (Incoming809.incoming949Chart x d n S hn q).projection 0 e)
    (T : Frame4) (hT : ∀ v, incomingNativeCover n v = T (coneModel n v)) :
    (oi) incoming_center ∈ e.target ∧
      ((e.symm : (X₀) → Plane) ∘ (oi)) =ᶠ[𝓝 incoming_center]
        ((T.symm : Plane → Plane) ∘ (Subtype.val : incomingCapBall → Plane)) := by
  let j := openInclusionPartialDiffeomorph I₄ incomingCapBall q
  let B (z : Plane) : incomingCapBall := incomingNativeBallMap n (incoming863InverseChart q z)
  have hzero : axisBase (0 : Axis2) = 0 := map_zero inclAxis
  have hcone : coneModel n (0 : Plane) = 0 := by
    simpa only [hzero] using cone_axis n (0 : Axis2)
  have hsrc : (0 : Plane) ∈ e.source := by simpa only [hzero] using he.1
  have hu' : axisBase (0 : Axis2) ∈ (incoming863InverseChart q).source := hu
  have hdom : (0 : Plane) ∈ (incoming863InverseChart q).source := by
    simpa only [hzero] using hu'
  have hBall (z : Plane) (hz : z ∈ (incoming863InverseChart q).source) :
      (B z).val = T (coneModel n z) := by
    have hval : (incoming863InverseChart q z).val = z := j.toPartialEquiv.right_inv hz
    change incomingNativeCover n (incoming863InverseChart q z).val = T (coneModel n z)
    rw [hval]
    exact hT z
  have hb0 : B 0 = incoming_center := by
    apply Subtype.ext
    change (B 0).val = 0
    rw [hBall 0 hdom, hcone, map_zero]
  have hAnch : ∀ᶠ z in 𝓝 (0 : Plane), (oi) (B z) = e (coneModel n z) := by
    have hs := he.2
    rw [hzero] at hs
    k036_done hs
  have hBase : (oi) incoming_center = e 0 := by
    have h := hAnch.self_of_nhds
    rw [hb0, hcone] at h
    exact h
  have hC : Tendsto (coneModel n) (𝓝 (0 : Plane)) (𝓝 (0 : Plane)) := by
    have hCont : Tendsto (coneModel n) (𝓝 (0 : Plane)) (𝓝 (coneModel n 0)) :=
      (cone_cont n hn).continuousAt
    simpa only [hcone] using hCont
  have hNear : ∀ᶠ z in 𝓝 (0 : Plane), ∀ y : incomingCapBall,
      y.val = T z → e.symm ((oi) y) = z := by
    apply cone_eventually n hn (fun z => ∀ y : incomingCapBall, y.val = T z → e.symm ((oi) y) = z)
    filter_upwards [hAnch, (incoming863InverseChart q).open_source.mem_nhds hdom,
      hC.eventually (e.open_source.mem_nhds hsrc)] with z hz hdhe hze
    intro y hy
    have hEq : y = B z := Subtype.ext (hy.trans (hBall z hdhe).symm)
    rw [hEq, hz]
    exact e.toPartialEquiv.left_inv hze
  have hTo : Tendsto (fun y : incomingCapBall => T.symm y.val) (𝓝 incoming_center)
      (𝓝 (0 : Plane)) := by
    have hc : Continuous (fun y : incomingCapBall => T.symm y.val) :=
      T.symm.continuous.comp continuous_subtype_val
    have hAt : T.symm incoming_center.val = 0 := T.symm.map_zero
    rw [← hAt]
    exact hc.continuousAt
  refine ⟨hBase.symm ▸ e.toPartialEquiv.map_source hsrc, ?_⟩
  filter_upwards [hTo.eventually hNear] with y hy
  exact hy y (T.apply_symm_apply y.val).symm

theorem incoming_center_det (q : incomingCapBall)
    (hu : axisBase 0 ∈ (Incoming809.incoming949Chart x d n S hn q).domain)
    (e : lift0) (he : anchored n (Incoming809.incoming949Chart x d n S hn q).projection 0 e) :
    0 < ((show TangentMat from mfderiv I₄ I₄ e.symm ((oi) incoming_center)).comp
      (show TangentMat from mfderiv I₄ I₄ (oi) incoming_center)).det := by
  obtain ⟨T, hT, hA⟩ := incoming_cone_reduction n
  obtain ⟨hp, hG⟩ := incoming_center_germ x d n hn S q hu e he T hT
  have hInv : MDifferentiableAt I₄ I₄ (e.symm : (X₀) → Plane) ((oi) incoming_center) :=
    e.symm.mdifferentiableAt (by simp) hp
  have hOi : MDifferentiableAt I₄ I₄ (oi) incoming_center :=
    (incoming_inclusion_smooth x d n S).mdifferentiableAt (by simp)
  have hVal : MDifferentiableAt I₄ I₄ (Subtype.val : incomingCapBall → Plane) incoming_center :=
    (contMDiff_subtype_val (I := I₄) (U := incomingCapBall) (n := ∞)).mdifferentiableAt (by simp)
  have hTsm : MDifferentiableAt I₄ I₄ (T.symm : Plane → Plane) incoming_center.val :=
    (T.symm.toContinuousLinearMap.contMDiffAt (n := ∞)).mdifferentiableAt (by simp)
  have hValId :
      (show TangentMat from mfderiv I₄ I₄ (Subtype.val : incomingCapBall → Plane) incoming_center) =
        ContinuousLinearMap.id ℝ Plane :=
    GP041071.openInclusion_mfderiv_eq_id incomingCapBall incoming_center
  have hTderiv :
      (show TangentMat from mfderiv I₄ I₄ (T.symm : Plane → Plane) incoming_center.val) =
        T.symm.toContinuousLinearMap := by
    exact (mfderiv_eq_fderiv (f := (T.symm : Plane → Plane)) (x := incoming_center.val)).trans
      (T.symm.toContinuousLinearMap.hasFDerivAt.fderiv)
  have hTail :
      ((show TangentMat from mfderiv I₄ I₄ (T.symm : Plane → Plane) incoming_center.val).comp
        (show TangentMat from mfderiv I₄ I₄ (Subtype.val : incomingCapBall → Plane) incoming_center)) =
          T.symm.toContinuousLinearMap := by
    rw [hTderiv, hValId, ContinuousLinearMap.comp_id]
  have hComp :
      ((show TangentMat from mfderiv I₄ I₄ e.symm ((oi) incoming_center)).comp
        (show TangentMat from mfderiv I₄ I₄ (oi) incoming_center)) =
          T.symm.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    have h₁ := DFunLike.congr_fun (mfderiv_comp incoming_center hInv hOi) v
    have h₂ := DFunLike.congr_fun (hG.mfderiv_eq (I := I₄) (I' := I₄)) v
    have h₃ := DFunLike.congr_fun (mfderiv_comp incoming_center hTsm hVal) v
    exact h₁.symm.trans (h₂.trans (h₃.trans (DFunLike.congr_fun hTail v)))
  rw [hComp]
  have hpos := incoming_cone_pos n T hT hA hn
  have hmul : T.toLinearMap.det * T.symm.toLinearMap.det = 1 := T.toLinearEquiv.det_mul_det_symm
  exact (mul_pos_iff_of_pos_left hpos).mp (hmul.symm ▸ (show (0 : ℝ) < 1 from zero_lt_one))

#print axioms incoming_diff_bijective
#print axioms incoming_center_det

end Knot036.Chart
end
