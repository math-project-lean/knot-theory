import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG02ActualCompactPhaseShrink
noncomputable section
set_option autoImplicit false
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG02
open GC03 GC04 GC07
variable {m : ℕ} {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Y] [ChartedSpace H Y]
    [IsManifold I ∞ Y]
local notation "Iv" => 𝓘(ℝ, Coord m)
theorem tangent_chart_roundtrip {E' H' Y' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace Y'] [ChartedSpace H' Y']
    (e : OpenPartialHomeomorph Y Y') (he : ContMDiffOn I J ∞ e e.source)
    (hi : ContMDiffOn J I ∞ e.symm e.target) (z : TangentBundle I Y) (hz : z.proj ∈ e.source) :
    tangentMap J I e.symm (tangentMap I J e z) = z := by
  have de := (he.contMDiffAt (e.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
  have di := (hi.contMDiffAt (e.open_target.mem_nhds (e.map_source hz))).mdifferentiableAt (by simp)
  have hc := mfderiv_comp z.proj di de
  have eq : (e.symm ∘ (e : Y → Y')) =ᶠ[𝓝 z.proj] id := e.eventually_left_inverse hz
  rw [eq.mfderiv_eq,mfderiv_id] at hc
  apply Bundle.TotalSpace.ext (e.left_inv hz)
  apply heq_of_eq
  exact (congrArg (fun L => L z.2) hc).symm
theorem chart_tangent_cont {E' H' Y' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace Y'] [ChartedSpace H' Y']
    [IsManifold J ∞ Y'] (f : Y → Y') {U : Set Y} (ou : IsOpen U) (sm : ContMDiffOn I J ∞ f U) :
    ContinuousOn (tangentMap I J f) (Bundle.TotalSpace.proj ⁻¹' U) := by
  apply (sm.continuousOn_tangentMapWithin (by simp) ou.uniqueMDiffOn).congr
  intro z hz
  refine Bundle.TotalSpace.ext (x := tangentMap I J f z) (y := tangentMapWithin I J f U z) rfl ?_
  apply heq_of_eq
  change mfderiv _ _ f _ _ = mfderivWithin _ _ f _ _ _
  rw [mfderivWithin_eq_mfderiv (ou.uniqueMDiffOn z.proj hz) ((sm.contMDiffAt (ou.mem_nhds hz)).mdifferentiableAt (by simp))]
def intrinsicTangentChart (e : OrdinaryChart (M:=Y) I m) : OpenPartialHomeomorph (TangentBundle I Y) (Phase m) :=
  let T : OpenPartialHomeomorph (TangentBundle I Y) (TangentBundle Iv (Coord m)) :=
    { toFun := tangentMap I Iv e.chart
      invFun := tangentMap Iv I e.chart.symm
      source := Bundle.TotalSpace.proj ⁻¹' e.chart.source
      target := Bundle.TotalSpace.proj ⁻¹' e.chart.target
      map_source' := fun z hz => e.chart.map_source hz
      map_target' := fun z hz => e.chart.map_target hz
      left_inv' := tangent_chart_roundtrip e.chart e.smooth e.inverse
      right_inv' := tangent_chart_roundtrip e.chart.symm e.inverse e.smooth
      open_source := e.chart.open_source.preimage (FiberBundle.continuous_proj _ _)
      open_target := e.chart.open_target.preimage (FiberBundle.continuous_proj _ _)
      continuousOn_toFun := chart_tangent_cont _ e.chart.open_source e.smooth
      continuousOn_invFun := chart_tangent_cont _ e.chart.open_target e.inverse }
  T.trans (tangentBundleModelSpaceHomeomorph Iv).toOpenPartialHomeomorph
#print axioms intrinsicTangentChart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG02
