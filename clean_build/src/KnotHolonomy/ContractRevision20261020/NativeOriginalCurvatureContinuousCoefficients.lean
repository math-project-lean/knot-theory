import KnotHolonomy.ContractRevision20261020.NativeOriginalCurvatureEllipticGain

/-! One continuous representative for each original chart coefficient of
the SAME canonical curvature. Genuine local elliptic gain is followed by
countable gluing and pointwise overlap uniqueness; no continuity of the
canonical Lp function's arbitrary null-set values is asserted. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeOriginalCanonicalChartSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open NativeCovariantCalculus NativeContinuousRepresentatives
open NativeCanonicalSolutionCurvature

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  (hμ : ASDGeometry.MetricVolumeCondition G g μ) (m : ℕ) (hm : 4 ≤ m)

/-- Genuine variable-metric elliptic gain supplies one continuous
representative on the WHOLE actual common chart, for this same original
curvature coefficient. The equality is with its original a.e. class. -/
theorem canonicalOriginalSolutionCurvature_coefficient_continuous_representative
    (u : ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m)
    (q : ASDGeometry.Complement G) (index : Fin 2 → Fin 4)
    (out : Fin ASDDomains.coefficientDimension) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    let U := chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q
    let f := tensorCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
      (fun x => (canonicalOriginalSolutionCurvature E J atlas g μ Aref Dref hμ m
        (by omega) u x).toContinuousMultilinearMap) q index out
    ∃ R : Model 4 → ℝ, ContinuousOn R U ∧ f =ᵐ[volume.restrict U] R := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  dsimp only
  apply nativeContinuousRepresentative_glue volume
  intro x
  obtain ⟨Q,hQ,hxQ,hQU,hreg⟩ :=
    canonicalOriginalSolutionCurvature_localFourier_three_neighborhood
      E J atlas g μ Aref Dref hμ m hm u q x.val out x.property
  obtain ⟨V,hV,hxV,hVQ,R,hR,heq,hbound⟩ :=
    nativeLocalFourierSobolev_neighborhood_continuous_representative Q hQ _ 3 (by norm_num)
      (hreg index) x.val hxQ
  exact ⟨V,hV,hxV,hVQ.trans hQU,R,hR,heq⟩

/-- A fixed choice of the unique continuous scalar representatives of
this one curvature class; later tensor reconstruction uses this single
family for all chart and fiber-coordinate indices. -/
def canonicalOriginalCurvatureContinuousChartCoefficient
    (u : ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m)
    (q : ASDGeometry.Complement G) (index : Fin 2 → Fin 4)
    (out : Fin ASDDomains.coefficientDimension) : Model 4 → ℝ :=
  Classical.choose (canonicalOriginalSolutionCurvature_coefficient_continuous_representative
    E J atlas g μ Aref Dref hμ m hm u q index out)

theorem canonicalOriginalCurvatureContinuousChartCoefficient_spec
    (u : ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m)
    (q : ASDGeometry.Complement G) (index : Fin 2 → Fin 4)
    (out : Fin ASDDomains.coefficientDimension) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    let U := chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q
    ContinuousOn (canonicalOriginalCurvatureContinuousChartCoefficient
      E J atlas g μ Aref Dref hμ m hm u q index out) U ∧
    tensorCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
      (fun x => (canonicalOriginalSolutionCurvature E J atlas g μ Aref Dref hμ m
        (by omega) u x).toContinuousMultilinearMap) q index out =ᵐ[volume.restrict U]
      canonicalOriginalCurvatureContinuousChartCoefficient E J atlas g μ Aref Dref hμ m hm u q index out :=
  Classical.choose_spec (canonicalOriginalSolutionCurvature_coefficient_continuous_representative
    E J atlas g μ Aref Dref hμ m hm u q index out)

/-- The values on null sets are now forced by continuity: every other
continuous representative of that same scalar class agrees pointwise. -/
theorem canonicalOriginalCurvatureContinuousChartCoefficient_unique
    (u : ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m)
    (q : ASDGeometry.Complement G) (index : Fin 2 → Fin 4)
    (out : Fin ASDDomains.coefficientDimension) (R : Model 4 → ℝ) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    let U := chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q
    ContinuousOn R U →
    tensorCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
      (fun x => (canonicalOriginalSolutionCurvature E J atlas g μ Aref Dref hμ m
        (by omega) u x).toContinuousMultilinearMap) q index out =ᵐ[volume.restrict U] R →
    EqOn (canonicalOriginalCurvatureContinuousChartCoefficient
      E J atlas g μ Aref Dref hμ m hm u q index out) R U := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  dsimp only
  intro hR hAE
  have h := canonicalOriginalCurvatureContinuousChartCoefficient_spec
    E J atlas g μ Aref Dref hμ m hm u q index out
  exact nativeContinuousRepresentative_unique volume _
    (nativeWeakChartDomain_isOpen ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q)
    _ _ _ h.1 hR h.2 hAE

end KnotHolonomy.ContractRevision20261020.NativeOriginalCanonicalChartSobolev
