import K036IncomingMassChart
import CylinderTargetInverse
import RightBackEnergy
import CapClosedSquare
import LocalGreen036
import InteriorClip036
import Coeval036
import TangentEvaluation036
import PureTerms036
import NativeCube036
import OpenComparison036
import ColourPrimitive036
import NormalAxis036
import PoleSign036
import TwoDisks036
import Signal036
import FieldTests036
import BlocksMultiply036
import StokesDefect036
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

theorem field_vanish (a b : NForm M 1) (p : M) (ha : a.val p = 0) :
    field_pair C R a b p = 0 := by
  unfold field_pair
  split
  · rename_i hh
    let i := hh.choose
    have ht : (C i).symm (C i p) = p := (C i).toPartialEquiv.left_inv hh.choose_spec
    change (∑ k, inner ℝ (coord (C i) a.val (C i p) ![frameVector (R i (C i p)) k])
      (coord (C i) b.val (C i p) ![frameVector (R i (C i p)) k])) = 0
    apply Finset.sum_eq_zero
    intro k _
    have e : coord (C i) a.val (C i p) = 0 := by
      unfold coord face
      rw [show a.val ((C i).symm (C i p)) = 0 from by rw [ht,ha]]
      exact ContinuousAlternatingMap.ext fun _ => rfl
    rw [e]
    exact inner_zero_left _
  · rfl

theorem field_int (h : energy_book C ρ R) (a b : NForm M 1)
    (ha : IsCompact (supportF a)) : Integrable (field_pair C R a b) μ := by
  apply (field_cont C ρ R h a b).integrable_of_hasCompactSupport
  apply ha.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ isClosed_closure
  exact fun p hp => Classical.byContradiction fun hn =>
    hp (field_vanish C R a b p (zero_outside a hn))

theorem field_add (h : energy_book C ρ R) (a b v : NForm M 1) :
    field_pair C R (a + b) v = field_pair C R a v + field_pair C R b v := by
  funext p
  obtain ⟨i,z,hz,rfl⟩ := chart_cases C ρ h.1 p
  rw [Pi.add_apply,field_pair_chart C ρ R h _ _ i z hz,field_pair_chart C ρ R h _ _ i z hz,
    field_pair_chart C ρ R h _ _ i z hz,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← inner_add_left]
  rfl

def weak_div (a : NForm M 1) : Prop :=
  ∀ u : NForm M 0, IsCompact (supportF u) → (∫ p, field_pair C R (dForm u) a p ∂μ) = 0

#print axioms field_vanish
#print axioms field_int
#print axioms field_add
#print axioms weak_div
end Knot036.Tail
end
