import Curve708UniformMesh
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
def chartPhysicalSpeed
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (e : OpenPartialHomeomorph M E) (z : E×E) : ℝ :=
    Real.sqrt (G (e.symm z.1) (mfderiv 𝓘(ℝ,E) I e.symm z.1 z.2)
      (mfderiv 𝓘(ℝ,E) I e.symm z.1 z.2))
theorem chartPhysicalSpeed_continuousOn
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2))
    (e : OpenPartialHomeomorph M E)
    (hi : ContMDiffOn 𝓘(ℝ,E) I ∞ e.symm e.target) :
    ContinuousOn (chartPhysicalSpeed I G e) (e.target ×ˢ univ) := by
  have ct : ContinuousOn (tangentMap 𝓘(ℝ,E) I e.symm) (Bundle.TotalSpace.proj ⁻¹' e.target) := by
    apply (hi.continuousOn_tangentMapWithin (by simp) e.open_target.uniqueMDiffOn).congr
    intro z hz
    exact (tangentMapWithin_eq_tangentMap (e.open_target.uniqueMDiffOn z.proj hz)
      ((hi.contMDiffAt (e.open_target.mem_nhds hz)).mdifferentiableAt (by simp)) (p:=z)).symm
  have cf := ct.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,E)).symm.continuous.continuousOn
    (show MapsTo (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,E)).symm
      (e.target ×ˢ (univ:Set E)) (Bundle.TotalSpace.proj ⁻¹' e.target) from fun z hz=>hz.1)
  exact Real.continuous_sqrt.comp_continuousOn (cg.comp_continuousOn cf)
/-- Uniform continuity is derived from the true physical tensor on any compact
chart tangent family, not postulated as a replacement norm or metric. -/
theorem chartPhysicalSpeed_uniformOnCompact
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2))
    (e : OpenPartialHomeomorph M E)
    (hi : ContMDiffOn 𝓘(ℝ,E) I ∞ e.symm e.target)
    (C : Set (E×E)) (hc : IsCompact C) (sub : C⊆e.target ×ˢ univ)
    {ε : ℝ} (he : 0<ε) :
    ∃ δ : ℝ,0<δ ∧ ∀ z∈C,∀ w∈C,dist z w<δ →
      |chartPhysicalSpeed I G e z-chartPhysicalSpeed I G e w|<ε := by
  simpa [Real.dist_eq] using Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous ((chartPhysicalSpeed_continuousOn I G cg e hi).mono sub)) ε he
#print axioms chartPhysicalSpeed_continuousOn
#print axioms chartPhysicalSpeed_uniformOnCompact
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
