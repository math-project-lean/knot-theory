import Axis708ChartVelocityContinuity
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [TopologicalSpace W]
def translatedCutoffCoordinate (a b : E) (η : W → E) (w : W) (t : ℝ) : E :=
  a+Real.smoothTransition t • (b-a)+η w
def connectorCutoffCoordinate (a : E) (η : W → E) (w : W) (t : ℝ) : E :=
  a+Real.smoothTransition t • η w

theorem translatedCutoffCoordinate_derivative (a b : E) (η : W → E) (w : W) (t : ℝ) :
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (translatedCutoffCoordinate a b η w) t 1 =
      deriv Real.smoothTransition t • (b-a) := by
  have sm : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have h := ((((sm.differentiable (by simp)) t).hasDerivAt.smul_const (b-a)).const_add a).add_const (η w)
  rw [mfderiv_eq_fderiv]
  change fderiv ℝ (translatedCutoffCoordinate a b η w) t 1=_
  rw [fderiv_apply_one_eq_deriv]
  exact h.deriv
theorem connectorCutoffCoordinate_derivative (a : E) (η : W → E) (w : W) (t : ℝ) :
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (connectorCutoffCoordinate a η w) t 1 =
      deriv Real.smoothTransition t • η w := by
  have sm : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have h := (((sm.differentiable (by simp)) t).hasDerivAt.smul_const (η w)).const_add a
  rw [mfderiv_eq_fderiv]
  change fderiv ℝ (connectorCutoffCoordinate a η w) t 1=_
  rw [fderiv_apply_one_eq_deriv]
  exact h.deriv

theorem actualTranslatedPhysicalLength_continuous
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2))
    (e : PartialEquiv M E) (hi : ContMDiffOn 𝓘(ℝ,E) I ∞ e.symm e.target)
    (ud : UniqueMDiffOn 𝓘(ℝ,E) e.target)
    (a b : E) (η : W → E) (hη : Continuous η)
    (tube : ∀ w t,translatedCutoffCoordinate a b η w t∈e.target) :
    Continuous (fun w=>∫ t in (0:ℝ)..1,
      ambientSpeed I G (fun t=>e.symm (translatedCutoffCoordinate a b η w t)) t) := by
  have sm : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  apply actualPhysicalLength_continuous I G cg
  apply actualChartVelocity_continuous I e hi ud (translatedCutoffCoordinate a b η) ?_ tube ?_ ?_
  · intro w
    apply ContDiff.contMDiff
    exact (contDiff_const.add (Real.smoothTransition.contDiff.smul contDiff_const)).add contDiff_const
  · exact (continuous_const.add ((sm.continuous.comp continuous_snd).smul continuous_const)).add
      (hη.comp continuous_fst)
  · simp only [translatedCutoffCoordinate_derivative]
    exact ((sm.continuous_deriv (by simp)).comp continuous_snd).smul continuous_const

theorem actualConnectorPhysicalLength_continuous
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2))
    (e : PartialEquiv M E) (hi : ContMDiffOn 𝓘(ℝ,E) I ∞ e.symm e.target)
    (ud : UniqueMDiffOn 𝓘(ℝ,E) e.target)
    (a : E) (η : W → E) (hη : Continuous η)
    (tube : ∀ w t,connectorCutoffCoordinate a η w t∈e.target) :
    Continuous (fun w=>∫ t in (0:ℝ)..1,
      ambientSpeed I G (fun t=>e.symm (connectorCutoffCoordinate a η w t)) t) := by
  have sm : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  apply actualPhysicalLength_continuous I G cg
  apply actualChartVelocity_continuous I e hi ud (connectorCutoffCoordinate a η) ?_ tube ?_ ?_
  · intro w
    apply ContDiff.contMDiff
    exact contDiff_const.add (Real.smoothTransition.contDiff.smul contDiff_const)
  · exact continuous_const.add ((sm.continuous.comp continuous_snd).smul (hη.comp continuous_fst))
  · simp only [connectorCutoffCoordinate_derivative]
    exact ((sm.continuous_deriv (by simp)).comp continuous_snd).smul (hη.comp continuous_fst)
#print axioms translatedCutoffCoordinate_derivative
#print axioms connectorCutoffCoordinate_derivative
#print axioms actualTranslatedPhysicalLength_continuous
#print axioms actualConnectorPhysicalLength_continuous
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
