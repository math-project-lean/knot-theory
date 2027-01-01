import FourierForm036
import NativeIterate036
import MP05985OrderedThresholdHomotopy
import MP05986ActualNumberedClockV3
import SC36SourceInertia
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC28
import P040MP07SignedPairing
import ReadFour036
import K036TargetReadbacks
import KnotHolonomy.ContractRevision20261029.NativeNormalTopFormPullback
import KnotHolonomy.ContractRevision20261030.ActualRegularOriginalHighFredholm
import CurvatureSums
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Data.Sum.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Function.Basic
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.A12
import Lean.Elab.BuiltinCommand
import Lean.Elab.Term
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Defs
import Mathlib.MeasureTheory.Measure.Map
import P053FirstJetCoercivity
import P053IncomingAdjointReadback
import P053OutgoingAdjointReadback
import P037OriginalCalibratedCopyData
import P053IncomingBallChartMeasure
import P053IncomingCylinderOrientation
import P053N12CompactWeightSameQReadbacks
import P053N12OriginalActualWeightMatching
import P053ProductCoefficientReadback
import P053RefinedHodgeDescent
import P053TailChartMeasure
import OriginalProductInstances
import P053OrientedChartMeasure
import P053RefinedCoarseSquare
import P053RefinedSignedCore
import K036ForwardSource
import P053N12OriginalCoreDefect
import OrdinaryStar
import EndActiveWeight
import OrdinaryRegion
import K036PhysicalMixed
import NativeChartRules036
import OutsideRule
import NativeHeights036
import TargetOffCap
import GlobalOrderedBack
import ScatterRead
import SourceOffCap
import CapSourceRead
import LocalTargetBack
import NativeTargetBack
import OriginalPhysicalProjection
import OldCylinderDual
import CanonicalOutput
import RightIntegral
import SelectedDetection
import ClosedSourceFrame
import SourceMatch
import FlatSourceMatch036
import GradientReading036
import FlatClosedSourceFrame036
import RegularCut
import MinusSwitch036
import PlusSwitch036
import EndSpecial036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000
namespace Knot036.Tail
open Set Filter Function MeasureTheory Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets NativeInvariantSmoothing P038Geometry

open P036OriginalTargetDensity P043ChannelMeasureTransport P043NativeChannelCores
open Geometry.GG37 P039OriginalChannelDensity
universe u v
variable (D : OriginalNativeAnalyticChannel.{u,v})
local notation "E" => D.atlas.Model
local notation "U" i:arg => D.atlas.domain i
local notation "S₁" i:arg => NativeOrdered D.atlas.dimension 1 (D.colour i)
local notation "T₂" i:arg => (D.colour i × NativeAlternating D.atlas.dimension 2 (D.colour i))
local notation "C₀" i:arg => nativeColour D.atlas D.colour D.adjoint i
local instance (i : D.atlas.Chart) : FiniteDimensional ℝ (D.colour i) := D.adjoint.finiteDimensional i

def positiveStar : Prop :=
  ∀ i z, z ∈ (U i) → ∀ t, D.hodge.star i z t =
    starFour D.dimension_four (D.metric.tensor i) z t

def sFrame (i : D.atlas.Chart) : E → (S₁ i) ≃L[ℝ] Fibre :=
  srcFour D.dimension_four (U i) (D.metric.tensor i) (D.metric.symmetric i)
    (D.metric.positive i) (C₀ i)

def tFrame (i : D.atlas.Chart) : E → (T₂ i) →L[ℝ] Fibre :=
  tgtFour D.dimension_four (U i) (D.metric.tensor i) (D.metric.symmetric i)
    (D.metric.positive i) (C₀ i)

def iFrame (i : D.atlas.Chart) : E → Fibre →L[ℝ] (T₂ i) :=
  backFour D.dimension_four (U i) (D.metric.tensor i) (D.metric.symmetric i)
    (D.metric.positive i) (C₀ i)

def outputAt (i : D.atlas.Chart) (f : E → (S₁ i)) (z : E) : (T₂ i) :=
  project D.metric D.hodge i z (orderedCovariantTensor D.connection i f z)

def fourOp (i : D.atlas.Chart) (f : E → Fibre) (z : E) :=
  readOperator D.atlas D.colour D.metric D.connection D.hodge i
    (fun y => (sFrame D i y).symm.toContinuousLinearMap) (tFrame D i) f z

theorem fourOp_read (i : D.atlas.Chart) (s : E → (S₁ i)) (z : E) :
    fourOp D i (fun y => sFrame D i y (s y)) z = tFrame D i z (outputAt D i s z) := by
  have h : (fun y => (sFrame D i y).symm.toContinuousLinearMap (sFrame D i y (s y))) = s :=
    funext (fun y => (sFrame D i y).symm_apply_apply (s y))
  rw [fourOp,readOperator,h]
  rfl

theorem smooth_frames (i : D.atlas.Chart) :
    ContDiffOn ℝ ∞ (fun z => (sFrame D i z).toContinuousLinearMap) (U i) ∧
    ContDiffOn ℝ ∞ (fun z => (sFrame D i z).symm.toContinuousLinearMap) (U i) ∧
    ContDiffOn ℝ ∞ (tFrame D i) (U i) ∧ ContDiffOn ℝ ∞ (iFrame D i) (U i) :=
  four_smooth D.dimension_four (U i) (D.metric.tensor i) (D.metric.symmetric i)
    (D.metric.positive i) (C₀ i) (D.metric.smooth i)

theorem sFrame_norm (i : D.atlas.Chart) (z : E) (hz : z ∈ U i) (s : S₁ i) :
    ‖sFrame D i z s‖ ^ 2 =
      orderedCoefficientEnergy (nativeMetricFrame D.atlas D.metric i z) s := by
  exact (srcFour_norm D.dimension_four (U i) (D.metric.tensor i) (D.metric.symmetric i)
    (D.metric.positive i) (C₀ i) z hz s).trans (actualTangentFrame_energy D.metric i z hz s)

theorem tFrame_norm (h : positiveStar D) (i : D.atlas.Chart) (z : E) (hz : z ∈ U i)
    (t : T₂ i) (hs : D.hodge.star i z t.2 = t.2) :
    (‖tFrame D i z t‖ ^ 2 = ‖t.1‖ ^ 2 + (1/2 : ℝ) *
      orderedCoefficientEnergy (nativeMetricFrame D.atlas D.metric i z)
        t.2.toContinuousMultilinearMap) ∧ iFrame D i z (tFrame D i z t) = t := by
  obtain ⟨h₁,h₂⟩ := tgtFour_norm D.dimension_four (U i) (D.metric.tensor i) (D.metric.symmetric i)
    (D.metric.positive i) (C₀ i) z hz (frame_oriented D.metric i z hz) t
    ((h i z hz t.2).symm.trans hs)
  exact ⟨h₁.trans (congrArg (fun a => ‖t.1‖ ^ 2 + (1/2 : ℝ) * a)
    (actualTangentFrame_energy D.metric i z hz t.2.toContinuousMultilinearMap)),h₂⟩

theorem source_energy (i : D.atlas.Chart) (s : D.SourceCore) (z : E) (hz : z ∈ U i) :
    ‖sFrame D i z (s.val i z)‖ ^ 2 = sourceEnergy D 0 s (D.atlas.projection i z) := by
  have h := congrFun (P043GlobalOrderedChannelEnergy.source_read D 0 s) (D.atlas.projection i z)
  exact (sFrame_norm D i z hz _).trans ((zero_order_energy D 1 s i z hz).symm.trans h)

theorem target_energy (h : positiveStar D) (i : D.atlas.Chart) (t : D.TargetCore)
    (z : E) (hz : z ∈ U i) :
    ‖tFrame D i z (Knot036.Cutoff.observe D i z t)‖ ^ 2 =
      targetEnergy D 0 t (D.atlas.projection i z) := by
  refine (tFrame_norm D h i z hz _ (t.2.property i z hz)).1.trans ?_
  refine Eq.trans ?_ (target_zero_energy D t i z hz).symm
  apply congrArg (fun a => ‖t.1.val i z Fin.elim0‖ ^ 2 + (1/2 : ℝ) * a)
  apply Finset.sum_congr rfl
  intro p _
  let F := nativeMetricFrame D.atlas D.metric i z
  exact congrArg (fun v => ‖t.2.val.val i z v‖ ^ 2)
    (show (fun k : Fin 2 => F (p k)) = ![F (p 0),F (p 1)] by
      funext k; fin_cases k <;> rfl)

#print axioms positiveStar
#print axioms sFrame
#print axioms tFrame
#print axioms iFrame
#print axioms outputAt
#print axioms fourOp
#print axioms fourOp_read
#print axioms smooth_frames
#print axioms sFrame_norm
#print axioms tFrame_norm
#print axioms source_energy
#print axioms target_energy
end Knot036.Tail
end
