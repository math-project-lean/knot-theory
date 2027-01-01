import Axis708ConcreteConnectorLimit
import ArbitraryCurveBudget
noncomputable section
set_option autoImplicit false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [TopologicalSpace W]
omit [FiniteDimensional ℝ E] in
theorem arbitraryTranslation_velocity (c : ℝ → E) (sc : ContDiff ℝ 1 c) (v : E) (t : ℝ) :
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun t=>c t+v) t 1 = deriv c t := by
  rw [mfderiv_eq_fderiv]
  change fderiv ℝ (fun t=>c t+v) t 1=_
  rw [fderiv_apply_one_eq_deriv]
  exact (((sc.differentiable (by simp)) t).hasDerivAt.add_const v).deriv

theorem originalTranslatedC1Length_continuous
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2))
    (e : PartialEquiv M E) (hi : ContMDiffOn 𝓘(ℝ,E) I ∞ e.symm e.target)
    (ud : UniqueMDiffOn 𝓘(ℝ,E) e.target)
    (c : ℝ → E) (sc : ContDiff ℝ 1 c) (v : W → E) (cv : Continuous v)
    (tube : ∀ w t,c t+v w∈e.target) :
    Continuous (fun w : W=>∫ t in (0:ℝ)..1,
      ambientSpeed I G (fun t=>e.symm (c t+v w)) t) := by
  apply actualPhysicalLength_continuous I G cg
  apply actualChartVelocity_continuous I e hi ud (fun w t=>c t+v w) ?_ tube ?_ ?_
  · exact fun w=>(sc.add contDiff_const).contMDiff
  · exact (sc.continuous.comp continuous_snd).add (cv.comp continuous_fst)
  · simp only [arbitraryTranslation_velocity c sc]
    exact (sc.continuous_deriv (by simp)).comp continuous_snd
#print axioms originalTranslatedC1Length_continuous
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
