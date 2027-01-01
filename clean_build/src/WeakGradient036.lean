import OutgoingRetainedCross
import ComplexCapping036
import MapEvaluation036
import NativeComparison036
import FullGreen036
import BoxInteger036
import BoxEvaluation036
import BoxCenter036
import PositiveBox036
import ScalarCohomology036
import PairMaps036
import PositiveSheet036
import CutScalar036
import WeakGlobal036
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


open SC01 Manifold
open scoped Manifold
universe u v w
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M] {k : ℕ}
local notation "eu" => 𝓘(ℝ,Plane)

variable [IsManifold (eu) ∞ M] {ι : Type v}
variable (C : ι → Patch M) (ρ : ι → Plane → ℝ)

variable (R : ι → Plane → Frame4)

variable [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  (μ : Measure M) [IsFiniteMeasureOnCompacts μ] [Measure.IsOpenPosMeasure μ]

def gradient_test (U : Set Plane) (d : Plane → ℝ) (r : Plane → Frame4)
    (a : Plane → PE 1) : Prop :=
  ∀ f : Plane → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
    (∫ z in U, d z * ∑ j, inner ℝ
      (fderiv ℝ f z (frameVector (r z) j)) (a z ![frameVector (r z) j])) = 0

theorem weak_of_gradient (h : energy_book C ρ R) (hv : volume_charts C ρ μ)
    (a : NForm M 1)
    (hl : ∀ i, gradient_test (C i).target (ρ i) (R i) (coord (C i) a.val)) :
    weak_div C R μ a := by
  apply weak_global C ρ R μ h hv a
  intro i b hk hs
  obtain ⟨f,hf,hk',hs',he⟩ := cut_scalar (C i) b hk hs
  refine Eq.trans ?_ (hl i f hf hk' hs')
  apply setIntegral_congr_fun (C i).open_target.measurableSet
  intro z hz
  apply congrArg (ρ i z * ·)
  refine Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (fun v => inner ℝ v (row C R a i z j)) (he z hz (frameVector (R i z) j))

#print axioms gradient_test
#print axioms weak_of_gradient
end Knot036.Tail
end
