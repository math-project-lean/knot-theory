import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalBlowupCharts

/-! # Literal values of charts restricted to the actual open pieces -/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]

theorem open_halfspace_chart_apply {U : TopologicalSpace.Opens M} (a x : U) :
    chartAt (EuclideanHalfSpace 4) a x = chartAt (EuclideanHalfSpace 4) a.val x.val := rfl

theorem open_halfspace_chart_source {U : TopologicalSpace.Opens M} (a : U) :
    (chartAt (EuclideanHalfSpace 4) a).source = Subtype.val ⁻¹' (chartAt (EuclideanHalfSpace 4) a.val).source :=
  OpenPartialHomeomorph.subtypeRestr_source _ ⟨a⟩

theorem open_halfspace_chart_inverse_val {U : TopologicalSpace.Opens M} (a : U) (u : EuclideanHalfSpace 4)
    (hu : u ∈ (chartAt (EuclideanHalfSpace 4) a).target) :
    ((chartAt (EuclideanHalfSpace 4) a).symm u).val = (chartAt (EuclideanHalfSpace 4) a.val).symm u :=
  OpenPartialHomeomorph.subtypeRestr_symm_apply _ ⟨a⟩ hu

/-- The actual E4 value of the exterior chart inverse. -/
def globalOldChartInverseValue (d : ImmersedDisk K) (a : globalExteriorOpen d) (u : EuclideanHalfSpace 4) : E4 :=
  (((chartAt (EuclideanHalfSpace 4) a).symm u).val : E4)

theorem globalOldChartInverseValue_smooth (d : ImmersedDisk K) (a : globalExteriorOpen d) :
    ContMDiffOn (𝓡∂ 4) 𝓘(ℝ, E4) ∞ (globalOldChartInverseValue d a) (chartAt (EuclideanHalfSpace 4) a).target :=
  (globalExterior_value_smooth d).comp_contMDiffOn (contMDiffOn_chart_symm (I := 𝓡∂ 4) (n := ∞) (x := a))

/-- The actual old-shell value of a local chart inverse after normalized blowdown. -/
def globalLocalChartShellValue (d : ImmersedDisk K) (y : ActualDoublePoint d) (x : globalLocalOpen d y)
    (u : EuclideanHalfSpace 4) : PuncturedSpace d :=
  globalLocalShellMap d ⟨y, (chartAt (EuclideanHalfSpace 4) x).symm u⟩

theorem globalLocalChartShellValue_smooth (d : ImmersedDisk K) (y : ActualDoublePoint d) (x : globalLocalOpen d y) :
    ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ (globalLocalChartShellValue d y x) (chartAt (EuclideanHalfSpace 4) x).target :=
  (globalLocalShell_piece_smooth d y).comp_contMDiffOn (contMDiffOn_chart_symm (I := 𝓡∂ 4) (n := ∞) (x := x))

end KnotHolonomy.Dots.Development.ImmersedCobordism
