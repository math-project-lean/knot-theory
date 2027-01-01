import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05EuclideanOverlapCoordinates
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG06PositiveProductCoordinate
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
variable {X Y E F : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Read both actual factor overlaps on their genuine product chart and then
through a single fixed Euclidean splitting. The determinant remains positive
in the actual product chart, before any choice of a rank-eight primitive. -/
theorem actual_product_chart_positive_overlap (J : (E × E) ≃L[ℝ] F)
    (e f : OpenPartialHomeomorph X E) (g h : OpenPartialHomeomorph Y E)
    (p : X) (q : Y)
    (de : DifferentiableAt ℝ (actualRelativeChartOverlap e f) (e p))
    (dg : DifferentiableAt ℝ (actualRelativeChartOverlap g h) (g q))
    (pe : 0 < (fderiv ℝ (actualRelativeChartOverlap e f) (e p)).det)
    (pg : 0 < (fderiv ℝ (actualRelativeChartOverlap g h) (g q)).det) :
    let s := convertChartModel J (e.prod g)
    let t := convertChartModel J (f.prod h)
    DifferentiableAt ℝ (actualRelativeChartOverlap s t) (s (p,q)) ∧
      0 < (fderiv ℝ (actualRelativeChartOverlap s t) (s (p,q))).det := by
  let A := actualRelativeChartOverlap e f
  let B := actualRelativeChartOverlap g h
  have eq : (actualRelativeChartOverlap (e.prod g) (f.prod h) : E×E → E×E) = Prod.map A B := rfl
  have dP : DifferentiableAt ℝ
      (actualRelativeChartOverlap (e.prod g) (f.prod h)) ((e.prod g) (p,q)) := by
    rw [eq]
    exact (HasFDerivAt.prodMap (e p,g q) de.hasFDerivAt dg.hasFDerivAt).differentiableAt
  have det : 0 < (fderiv ℝ (actualRelativeChartOverlap (e.prod g) (f.prod h)) ((e.prod g) (p,q))).det := by
    rw [eq]
    change 0 < (fderiv ℝ (Prod.map A B) (e p,g q)).det
    simpa only [mul_one,one_mul] using GC11.positive_product_jacobian A B (e p) (g q) 1 1
      (by simpa only [mul_one] using pe) (by simpa only [mul_one] using pg)
  have s := convertChartModel_overlap_det J (e.prod g) (f.prod h) (p,q) dP
  exact ⟨s.1,s.2.symm ▸ det⟩

#print axioms actual_product_chart_positive_overlap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
