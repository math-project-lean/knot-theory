import PoolParts036
import CoreCuts036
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

variable {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
local notation "TT" => W × NativeAlternating 4 2 W

variable (A B : W →L[ℝ] ℂ)
    (hh : ∀ v w, inner ℝ v w = inner ℝ (A v) (A w) + inner ℝ (B v) (B w))

include hh in
theorem pool_end [CompleteSpace W] (r : M → ℝ) (h : core_cuts C ρ R μ r)
    (s : ι → Plane → TT) (hs : dual_data C ρ R s)
    (u v : NForm M 0) (a b : NForm M 2)
    (hu : chart_field C u (fun i z => view0 A (s i z).1))
    (hv : chart_field C v (fun i z => view0 B (s i z).1))
    (ha : chart_field C a (fun i z => view2 A (s i z).2))
    (hb : chart_field C b (fun i z => view2 B (s i z).2))
    (hi : Integrable (pool C ρ u v a b) μ)
    (ha' : dForm a = 0 → polar C R a 1 → Integrable (cross C ρ a a) μ →
      ∃ d : NForm M 1, dForm d = a ∧ quadratic_mass C R μ r d)
    (hb' : dForm b = 0 → polar C R b 1 → Integrable (cross C ρ b b) μ →
      ∃ d : NForm M 1, dForm d = b ∧ quadratic_mass C R μ r d) :
    ∀ i z, z ∈ (C i).target → s i z = 0 := by
  have hA := two_forms C ρ R h.1 s hs A a ha
  have hB := two_forms C ρ R h.1 s hs B b hb
  obtain ⟨iu,iv,ia,ib⟩ := pool_parts C ρ R μ h.1 u v a b hA.1 hB.1 hi
  have zu := quiet_core_zero C ρ R μ r h u (scalar_forms C ρ R μ h.1 h.2.1 s hs A u hu) iu
  have zv := quiet_core_zero C ρ R μ r h v (scalar_forms C ρ R μ h.1 h.2.1 s hs B v hv) iv
  have hz (i : ι) (z : Plane) (hz : z ∈ (C i).target) : (s i z).1 = 0 := by
    apply split_inner_zero A B hh
    · rw [← chart_signal C s A u hu i z hz,zu]
      rfl
    · rw [← chart_signal C s B v hv i z hz,zv]
      rfl
  have za := quiet_core_two C ρ R μ r h a hA.1 ia (ha' (hA.2 hz) hA.1 ia)
  have zb := quiet_core_two C ρ R μ r h b hB.1 ib (hb' (hB.2 hz) hB.1 ib)
  intro i z hzi
  exact Prod.ext (hz i z hzi) (split_two_zero A B hh _
    (chart_field_zero C _ a ha za i z hzi) (chart_field_zero C _ b hb zb i z hzi))

#print axioms pool_end
end Knot036.Tail
end
