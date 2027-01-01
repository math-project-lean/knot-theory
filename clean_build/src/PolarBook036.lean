import PairBound036
import EnergyBook036
import PatchIndex036
import TopTest036
import NativeHomotopy036
import GridTests036
import TraceTerms036
import JoinedCells036
import SmoothPrimitive036
import AxisTranslation036
import VerticalAxis036
import SliceFrame036
import ConeDegree036
import SixComplex036
import LocalOrthogonal036
import Stokes22036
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

def blocks (a : NForm M 2) (i : ι) (z : Plane) : Fin 6 → ℂ :=
  components (frameVector (R i z)) (coord (C i) a.val z)
def polar (a : NForm M 2) (σ : ℝ) : Prop :=
  ∀ i z, z ∈ (C i).target → ∀ k,
    blocks C R a i z (complementaryPair k) = σ • blocks C R a i z k

def cross (a b : NForm M 2) := top_reading C ρ (pair22 a b).val

theorem blocks_sub (a b : NForm M 2) (i : ι) (z : Plane) :
    blocks C R (a-b) i z = blocks C R a i z - blocks C R b i z := by
  funext k
  rfl

theorem cross_chart (h : energy_book C ρ R) (a b : NForm M 2)
    (i : ι) (z : Plane) (hz : z ∈ (C i).target) :
    cross C ρ a b ((C i).symm z) = qSix (blocks C R a i z) (blocks C R b i z) := by
  unfold cross
  rw [top_read_chart C ρ h.1 _ i _ hz]
  have eq : (coord (C i) (pair22 a b).val z unit).re / ρ i z =
      (coord (C i) (pair22 a b).val z (frameVector (R i z))).re := by
    have step : coord (C i) (pair22 a b).val z (frameVector (R i z)) =
        (R i z).toContinuousLinearMap.det • coord (C i) (pair22 a b).val z unit :=
      top_transform _ (R i z).toContinuousLinearMap unit
    rw [step, Complex.smul_re, smul_eq_mul]
    apply (div_eq_iff (h.1.2.2.1 i z hz).ne').mpr
    rw [mul_comm _ (ρ i z), ← mul_assoc,h.2.2.1 i z hz,one_mul]
  rw [eq,pair22,wedge22_coord]
  have ec : coord (C i) (conjugate a).val z =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).compContinuousAlternatingMap (coord (C i) a.val z) :=
    ContinuousAlternatingMap.ext fun _ => rfl
  rw [ec,components_wedge]
  rfl

theorem cross_polar (h : energy_book C ρ R) (a : NForm M 2) (ha : polar C R a 1)
    (i : ι) (z : Plane) (hz : z ∈ (C i).target) :
    cross C ρ a a ((C i).symm z) = ∑ k, ‖blocks C R a i z k‖^2 := by
  rw [cross_chart C ρ R h _ _ i _ hz]
  exact qSix_self _ (fun k => (ha i z hz k).trans (one_smul _ _))

theorem cross_anti (h : energy_book C ρ R) (a : NForm M 2) (ha : polar C R a (-1))
    (i : ι) (z : Plane) (hz : z ∈ (C i).target) :
    cross C ρ a a ((C i).symm z) = -(∑ k, ‖blocks C R a i z k‖^2) := by
  rw [cross_chart C ρ R h _ _ i _ hz]
  exact qSix_anti _ (fun k => (ha i z hz k).trans (neg_one_smul _ _))

theorem cross_sub (h : energy_book C ρ R) (a b : NForm M 2) (p : M) :
    cross C ρ (a-b) (a-b) p = cross C ρ a a p - 2 * cross C ρ b a p + cross C ρ b b p := by
  obtain ⟨i,z,hz,rfl⟩ := chart_cases C ρ h.1 p
  simp only [cross_chart C ρ R h _ _ i z hz, blocks_sub,qSix_sub]

#print axioms blocks
#print axioms polar
#print axioms cross
#print axioms blocks_sub
#print axioms cross_chart
#print axioms cross_polar
#print axioms cross_anti
#print axioms cross_sub
end Knot036.Tail
end
