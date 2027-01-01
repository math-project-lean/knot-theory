import DiffMultiply036
import ReadTop036
import ComplexForm036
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

def signal (a : NForm M 0) (p : M) : ℂ := a.val p 0

theorem signal_at (a : NForm M 0) (c : Patch M) :
    coord c a.val = fun z => view0 (ContinuousLinearMap.id ℝ ℂ) (signal a (c.symm z)) := by
  funext z
  apply ContinuousAlternatingMap.ext
  intro v
  rw [coord,face_at,view0_value]
  exact congrArg (a.val (c.symm z)) (Subsingleton.elim _ _)

theorem signal_smooth (a : NForm M 0) (c : Patch M) :
    ContDiffOn ℝ ∞ (signal a ∘ c.symm) c.target := by
  let e := ContinuousAlternatingMap.constOfIsEmptyLIE ℝ Plane ℂ (Fin 0)
  have h := e.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn
    (coord_smooth a c)
  rw [signal_at] at h
  exact h.congr fun z _ => (e.symm_apply_apply (signal a (c.symm z))).symm

theorem signal_cont (h : positive_coords C ρ) (a : NForm M 0) : Continuous (signal a) := by
  refine continuous_iff_continuousAt.mpr (fun p => ?_)
  obtain ⟨i,hi⟩ := h.1 p
  have hz := (C i).toPartialEquiv.map_source hi
  have hm := (signal_smooth a (C i)).continuousOn.continuousAt ((C i).open_target.mem_nhds hz)
  have hc := (C i).contMDiffOn.continuousOn.continuousAt ((C i).open_source.mem_nhds hi)
  exact (hm.comp hc).congr (by
    filter_upwards [(C i).open_source.mem_nhds hi] with y hy
    exact congrArg (signal a) ((C i).toPartialEquiv.left_inv hy))

theorem signal_deriv (a : NForm M 0) (c : Patch M) (z : Plane) (hz : z ∈ c.target)
    (v : Plane) : coord c (dForm a).val z ![v] = fderiv ℝ (signal a ∘ c.symm) z v := by
  rw [coord_d a c _ hz,signal_at]
  exact diff_signal c.open_target _ (signal_smooth a c) z hz v

theorem signal_zero (a : NForm M 0) (ha : ∀ p, signal a p = 0) : a = 0 := by
  apply Subtype.ext
  funext p
  apply ContinuousAlternatingMap.ext
  intro u
  rw [show u = 0 from Subsingleton.elim _ _]
  exact ha p

def bias (M : Type u) [TopologicalSpace M] [ChartedSpace Plane M]
    [IsManifold (eu) ∞ M] (c : ℂ) : NForm M 0 := by
  refine ⟨fun p => (view0 (ContinuousLinearMap.id ℝ ℂ) c).compContinuousLinearMap
    (0 : TangentSpace (eu) p →L[ℝ] Plane),form_chart_test _ (fun u => ?_)⟩
  exact (contDiffOn_const (c := view0 (ContinuousLinearMap.id ℝ ℂ) c)).congr
    (fun z _ => ContinuousAlternatingMap.ext fun v => rfl)

theorem signal_shift (a : NForm M 0) (c : ℂ) (p : M) :
    signal (a - bias M c) p = signal a p - c := rfl

#print axioms signal
#print axioms signal_at
#print axioms signal_smooth
#print axioms signal_cont
#print axioms signal_deriv
#print axioms signal_zero
#print axioms bias
#print axioms signal_shift
end Knot036.Tail
end
