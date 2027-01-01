import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05ActualChartPairTransition
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11CanonicalTypedStars
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
variable {Y E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y]
    [ChartedSpace E Y] [IsManifold 𝓘(ℝ,E) ∞ Y]

/-- An actual overlap of two coordinate maps with proved smooth forward and
inverse maps is differentiable at the same point of their open overlap. -/
theorem smooth_actual_coordinate_overlap (e f : OpenPartialHomeomorph Y E)
    (p : Y) (he : p ∈ e.source) (hf : p ∈ f.source)
    (ei : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm e.target)
    (ff : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f f.source) :
    DifferentiableAt ℝ (actualRelativeChartOverlap e f) (e p) := by
  let U := e.target ∩ e.symm ⁻¹' f.source
  have oU : IsOpen U := e.symm.continuousOn.isOpen_inter_preimage e.open_target f.open_source
  have pt : e p ∈ U := by
    refine ⟨e.map_source he,?_⟩
    change e.symm (e p) ∈ f.source
    rw [e.left_inv he]
    exact hf
  have cm : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (actualRelativeChartOverlap e f) U :=
    ff.comp (ei.mono inter_subset_left) (fun _ h => h.2)
  exact (contMDiffAt_iff_contDiffAt.mp (cm.contMDiffAt (oU.mem_nhds pt))).differentiableAt (by simp)

theorem canonical_native_chart_overlap_differentiable (p q a : Y)
    (hp : a ∈ (chartAt E p).source) (hq : a ∈ (chartAt E q).source) :
    DifferentiableAt ℝ (actualRelativeChartOverlap (chartAt E p) (chartAt E q)) (chartAt E p a) :=
  smooth_actual_coordinate_overlap _ _ a hp hq
    (contMDiffOn_chart_symm (I:=𝓘(ℝ,E)) (n:=∞) (x:=p))
    (contMDiffOn_chart (I:=𝓘(ℝ,E)) (n:=∞) (x:=q))

#print axioms smooth_actual_coordinate_overlap
#print axioms canonical_native_chart_overlap_differentiable
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
