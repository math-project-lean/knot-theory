import CutChart036
import Signal036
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

theorem cut_scalar (c : Patch M) (a : NForm M 0) (hk : IsCompact (supportF a))
    (hs : supportF a ⊆ c.source) :
    ∃ f : Plane → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ c.target ∧
      ∀ z ∈ c.target, ∀ v : Plane, coord c (dForm a).val z ![v] = fderiv ℝ f z v := by
  obtain ⟨hc,hsub⟩ := chart_cut_compact c a hk hs
  let e := ContinuousAlternatingMap.constOfIsEmptyLIE ℝ Plane ℂ (Fin 0)
  let f : Plane → ℂ := fun z => e.symm (chart_cut c a z)
  have hh : tsupport f ⊆ tsupport (chart_cut c a) := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro z hz
    exact subset_closure (show chart_cut c a z ≠ 0 from fun he =>
      hz (show f z = 0 from by unfold f; rw [he,map_zero]))
  have he (z : Plane) (hz : z ∈ c.target) : f =ᶠ[𝓝 z] signal a ∘ c.symm := by
    filter_upwards [c.open_target.mem_nhds hz] with w hw
    unfold f
    rw [chart_cut_mem c a w hw,signal_at]
    exact e.symm_apply_apply _
  refine ⟨f,?_,IsCompact.of_isClosed_subset hc (isClosed_tsupport _) hh,hh.trans hsub,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ c.target
    · exact ((signal_smooth a c).contDiffAt (c.open_target.mem_nhds hz)).congr_of_eventuallyEq (he z hz)
    · have hz' : z ∉ tsupport f := fun hm => hz (hsub (hh hm))
      exact (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp hz')
  · intro z hz v
    rw [signal_deriv a c z hz,(he z hz).fderiv_eq]

#print axioms cut_scalar
end Knot036.Tail
end
