import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07IntrinsicGeodesic
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07
open GC03
variable {m : ℕ} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
def ordinaryManifoldChart (L : E ≃L[ℝ] Coord m) (p : M) : OrdinaryChart (M := M) 𝓘(ℝ,E) m where
  chart := (chartAt E p).trans L.toHomeomorph.toOpenPartialHomeomorph
  smooth := by
    have h := L.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_chart (I := 𝓘(ℝ,E)) (n := ∞) (x := p))
    exact h.mono inter_subset_left
  inverse := by
    have h := contMDiffOn_chart_symm (I := 𝓘(ℝ,E)) (n := ∞) (x := p)
    exact h.comp L.symm.contDiff.contMDiff.contMDiffOn inter_subset_right
theorem ordinaryManifoldChart_center (L : E ≃L[ℝ] Coord m) (p : M) :
    p ∈ (ordinaryManifoldChart L p).chart.source := ⟨mem_chart_source _ _,mem_univ _⟩
#print axioms ordinaryManifoldChart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07
