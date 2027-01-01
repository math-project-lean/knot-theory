import BasicShell036
import TiltRows036
import RecoverMass036
import AxisTime036
import FrameAxis036
import K036IncomingMassChart
import CylinderTargetInverse
import StripBound036
import RightBackEnergy
import CapClosedSquare
import CompactDivergence036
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
import EntryPull036
import ExitPull036
import ColumnPair036
import CartanSix036
import ColourSquares036
import PulseForm036
import PrimalPolar036
import CarryForm036
import ExitPost036
import DualGradient036
import FieldTests036
import BlocksMultiply036
import StokesDefect036
import EntryFlatPatch036
import ExitFlatPatch036
import WeakClosedCap036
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

variable [IsManifold (eu) ∞ M]
local notation "PSC" n:arg => ((Plane × ℝ) [⋀^Fin n]→L[ℝ] ℂ)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace V Y] {γ : ℝ}

open P037MetricGluing
variable {ι : Type w} (C : ι → Patch M) (ρ : ι → Plane → ℝ) (R : ι → Plane → Frame4)
variable (e : PartialDiffeomorph (𝓘(ℝ,V).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,Plane) (Y × ℝ) M ∞) (r : M → ℝ)
variable [CompactSpace Y] [T2Space M]
def mixed (h : collared e γ r) (a : NForm M 1) (w : M → ℝ) (s t : ℝ) (p : M) :=
  w p * field_pair C R (moved e r h s a) (moved e r h t a) p

theorem mixed_good (h : collared e γ r) (hb : energy_book C ρ R) (a : NForm M 1)
    (w : M → ℝ) (hw : ∀ p, 0 ≤ w p) (s t : ℝ) (p : M) :
    let F := mixed C R e r h a w
    0 ≤ F s s p ∧ ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      2 * u * v * F s t p ≤ u ^ 2 * F s s p + v ^ 2 * F t t p := by
  intro F
  refine ⟨mul_nonneg (hw p) (field_nonneg C ρ R hb _ p),?_⟩
  intro u v _ _
  obtain ⟨i,z,hz,rfl⟩ := chart_cases C ρ hb.1 p
  unfold F mixed
  rw [field_pair_chart C ρ R hb _ _ i z hz,field_pair_chart C ρ R hb _ _ i z hz,
    field_pair_chart C ρ R hb _ _ i z hz]
  exact (tilt_rows (row C R (moved e r h s a) i z) (row C R (moved e r h t a) i z)
    _ (hw _) u v).2

theorem mixed_zero (h : collared e γ r) (a : NForm M 1)
    (w : M → ℝ) (s t : ℝ) (p : M) (hp : w p = 0) :
    mixed C R e r h a w s t p = 0 := by rw [mixed,hp,zero_mul]
#print axioms mixed
#print axioms mixed_good
#print axioms mixed_zero
end Knot036.Tail
end
