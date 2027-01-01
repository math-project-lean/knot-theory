import AddedCapsRead
import RetainedBackEnergy
import IncomingZone
import TargetMatch
import FlatTargetMatch036
import CochainOff036
import OrdinaryExtension036
import TopEval036
import PointMultiplicity036
import ClampedSeed036
import ActualCycle036
import RelativePeriod036
import ExactPole036
import ContractBound036
import WalkCross036
import PulseAxis036
import InnerCut036
import PrimalGradient036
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
theorem moving_bound (h : collared e γ r) (hs : straight_end C R e) (hb : energy_book C ρ R)
    (H : M → ℝ) (he : ∀ p, 0 < r p → H p = r p) (a : NForm M 2) (ha : polar C R a 1)
    (i : ι) (z : Plane) (hz : z ∈ (C i).target) (hp : 0 < r ((C i).symm z))
    (s : ℝ) (ht : 0 < r ((C i).symm z)+s) (l : Fin 4) :
    ‖side (sweep (travel e γ) (C i).symm) a.val (z,s) ![(0,1),(frameVector (R i z) l,0)]‖^2 ≤
      2 * cross C ρ a a (walk e γ s ((C i).symm z)) := by
  obtain ⟨j,hy⟩ := hb.1.1 (walk e γ s ((C i).symm z))
  have hh := cross_polar C ρ R hb a ha j _ ((C j).toPartialEquiv.map_source hy)
  rw [show (C j).symm ((C j) (walk e γ s ((C i).symm z))) = walk e γ s ((C i).symm z) from
    (C j).toPartialEquiv.left_inv hy] at hh
  have h1 := moved_two C R e r h hs s a i j z hz hp ht hy
  have h2 : cross C ρ a a (walk e γ s ((C i).symm z)) =
      ∑ k, ‖blocks C R (moved e r h s a) i z k‖^2 := hh.trans h1.symm
  rw [pulse_two C R e r h hs H he a i z hz hp s ht,h2]
  exact contract_bound (frameVector (R i z)) (gradient C R H i z)
    (coord (C i) (moved e r h s a).val z) (axis_gradient C R e r h hs H he i z hz hp).1 l

theorem moving_four (h : collared e γ r) (hs : straight_end C R e) (hb : energy_book C ρ R)
    (a : NForm M 1) (i : ι) (z : Plane) (hz : z ∈ (C i).target)
    (hp : 0 < r ((C i).symm z)) (s : ℝ) (ht : 0 < r ((C i).symm z)+s) :
    (∑ j, ‖coord (C i) (moved e r h s a).val z ![frameVector (R i z) j]‖^2) =
      field_pair C R a a (walk e γ s ((C i).symm z)) := by
  rw [← moved_pair C ρ R e r h hs hb s a a _ hp ht,field_pair_chart C ρ R hb _ _ i z hz]
  simp only [real_inner_self_eq_norm_sq]
#print axioms moving_bound
#print axioms moving_four
end Knot036.Tail
end
