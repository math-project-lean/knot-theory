import FullCapIntrinsicMetricLaws
noncomputable section
set_option autoImplicit false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
/-- The actual relative intrinsic pseudometric, not the restriction of full-space distance. -/
@[instance_reducible] def intrinsic805PseudoEMetric
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ) (U : Set M) :
    PseudoEMetricSpace U where
  edist a b := ambientIntrinsic I G U a.val b.val
  edist_self a := ambientIntrinsic_self I G U a.val a.property
  edist_comm a b := ambientIntrinsic_symm I G U a.val b.val
  edist_triangle a b c := ambientIntrinsic_triangle I G U a.val b.val c.val
 theorem intrinsic805PseudoEMetric_edist
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ) (U : Set M) (a b : U) :
    (intrinsic805PseudoEMetric I G U).edist a b = ambientIntrinsic I G U a.val b.val := rfl
#print axioms intrinsic805PseudoEMetric
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
