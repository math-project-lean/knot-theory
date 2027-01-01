import OneBasis036
import RetainedClosedOutside
import PullPair036
import PolarBook036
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

theorem field_cont (h : energy_book C ρ R) (a b : NForm M 1) :
    Continuous (field_pair C R a b) := by
  apply cont_on_charts C h.1.1
  intro i
  exact (one_sq_cont (R i) (h.2.1 i) _ _ (coord_smooth a (C i))
    (coord_smooth b (C i))).congr (field_pair_chart C ρ R h a b i)

theorem field_zero (h : energy_book C ρ R) (a : NForm M 1)
    (ha : ∀ p, field_pair C R a a p = 0) : a = 0 := by
  refine Subtype.ext (coord_ext C h.1.1 (fun i z hz => ?_))
  have he := ha ((C i).symm z)
  rw [field_sq_chart C ρ R h a i z hz] at he
  exact (one_sq_zero _ _ he).trans (ContinuousAlternatingMap.ext fun _ => rfl)

theorem blocks_zero (a : NForm M 2) (i : ι) (z : Plane) (ha : a.val ((C i).symm z) = 0) :
    blocks C R a i z = 0 := by
  funext k
  simp [blocks,components,coord,face,ha]

theorem polar_zero (h : energy_book C ρ R) (a : NForm M 2)
    (ha : polar C R a 1 ∨ polar C R a (-1))
    (hz : ∀ p, cross C ρ a a p = 0) : a = 0 := by
  refine Subtype.ext (coord_ext C h.1.1 (fun i z hi => ?_))
  have he := hz ((C i).symm z)
  have hsq : (∑ k, ‖blocks C R a i z k‖^2) = 0 := by
    rcases ha with ha|ha
    · rwa [cross_polar C ρ R h a ha i z hi] at he
    · rwa [cross_anti C ρ R h a ha i z hi,neg_eq_zero] at he
  refine (components_zero (R i z) _ ?_).trans (ContinuousAlternatingMap.ext fun _ => rfl)
  intro k
  have hv : ‖blocks C R a i z k‖^2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsq k (Finset.mem_univ k)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hv)

theorem cross_nonneg (h : energy_book C ρ R) (a : NForm M 2)
    (ha : polar C R a 1) (p : M) : 0 ≤ cross C ρ a a p := by
  obtain ⟨i,z,hz,rfl⟩ := chart_cases C ρ h.1 p
  rw [cross_polar C ρ R h a ha i z hz]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

#print axioms field_cont
#print axioms field_zero
#print axioms blocks_zero
#print axioms polar_zero
#print axioms cross_nonneg
end Knot036.Tail
end
