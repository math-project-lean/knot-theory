import Axis708TranslatedPhysicalLength
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [TopologicalSpace W]
theorem actualCutoffConnectorLength_tendsto_zero
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2))
    (e : PartialEquiv M E) (hi : ContMDiffOn 𝓘(ℝ,E) I ∞ e.symm e.target)
    (ud : UniqueMDiffOn 𝓘(ℝ,E) e.target)
    (a : E) (η : W → E) (hη : Continuous η)
    (tube : ∀ w t,connectorCutoffCoordinate a η w t∈e.target)
    (w₀ : W) (hz : η w₀=0) :
    Tendsto (fun w=>∫ t in (0:ℝ)..1,
      ambientSpeed I G (fun t=>e.symm (connectorCutoffCoordinate a η w t)) t)
      (𝓝 w₀) (𝓝 (0:ℝ)) := by
  have h := (actualConnectorPhysicalLength_continuous I G cg e hi ud a η hη tube).continuousAt (x:=w₀)
  change Tendsto (fun w=>∫ t in (0:ℝ)..1,
    ambientSpeed I G (fun t=>e.symm (connectorCutoffCoordinate a η w t)) t)
      (𝓝 w₀) (𝓝 (∫ t in (0:ℝ)..1,
        ambientSpeed I G (fun t=>e.symm (connectorCutoffCoordinate a η w₀ t)) t)) at h
  have zero : (fun t=>e.symm (connectorCutoffCoordinate a η w₀ t)) = fun _ : ℝ=>e.symm a := by
    funext t
    simp [connectorCutoffCoordinate,hz]
  rw [zero,actualConstantPhysicalLength_zero I G (e.symm a)] at h
  exact h
#print axioms actualCutoffConnectorLength_tendsto_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
