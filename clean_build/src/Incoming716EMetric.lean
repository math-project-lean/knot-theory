import Incoming716Separation
import FullCapIntrinsicMetricLaws
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [T : TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [LocallyCompactSpace M] [SigmaCompactSpace M] [T2Space M]

@[instance_reducible] def locallyCompactPhysicalEMetric
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (pos : ∀ q v,v≠0 → 0<G q v v)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2)) :
    EMetricSpace M where
  edist := ambientIntrinsic I G univ
  edist_self a := ambientIntrinsic_self I G univ a (mem_univ _)
  edist_comm := ambientIntrinsic_symm I G univ
  edist_triangle := ambientIntrinsic_triangle I G univ
  eq_of_edist_eq_zero {x y} e := (locallyCompactPhysicalIntrinsic_eq_zero_iff I G pos cg x y).mp e

theorem locallyCompactPhysicalEMetric_edist
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (pos : ∀ q v,v≠0 → 0<G q v v)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2)) (a b : M) :
    (locallyCompactPhysicalEMetric I G pos cg).edist a b = ambientIntrinsic I G univ a b := rfl

theorem originalOpen_isLocallyCompactPhysicalEMetricOpen
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (pos : ∀ q v,v≠0 → 0<G q v v)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2)) (U : Set M) (ho : IsOpen U) :
    @IsOpen M (locallyCompactPhysicalEMetric I G pos cg).toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace U := by
  let D := locallyCompactPhysicalEMetric I G pos cg
  apply (@EMetric.isOpen_iff M U D.toPseudoEMetricSpace).mpr
  intro p hp
  obtain ⟨eps,he,ball⟩ := locallyCompactPhysicalIntrinsic_small_ball I G pos cg p U ho hp
  refine ⟨ENNReal.ofReal eps, ENNReal.ofReal_pos.mpr he,?_⟩
  intro y hy
  apply ball y
  change ambientIntrinsic I G univ y p < _ at hy
  rw [ambientIntrinsic_symm I G univ p y]
  exact hy

#print axioms locallyCompactPhysicalEMetric
#print axioms originalOpen_isLocallyCompactPhysicalEMetricOpen
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
