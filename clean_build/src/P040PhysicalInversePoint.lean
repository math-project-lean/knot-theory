import P040ExplicitChartNorms
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
open Set CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sphere
open PD04 PD05
theorem physical_inverse_of_coordinate {Y E : Type} [TopologicalSpace Y] [T2Space Y] [T1Space Y]
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
 (n : ℕ) (e : OpenPartialHomeomorph Y E) (p : Y) (hp : p ∈ e.source)
 (a : integralLocalHomology n p) (μ : integralLocalHomology n (0:E))
 (h : physicalChartToZero n e p hp a = μ) :
 a = (actualPhysicalChartNormalizingIso n e p hp).inv.hom μ := by
 let I := actualPhysicalChartNormalizingIso n e p hp
 have hI : I.hom.hom a = μ := by
  dsimp only [I]
  rw [actualPhysicalChartNormalizingIso_hom]
  exact h
 exact (ConcreteCategory.congr_hom I.hom_inv_id a).symm.trans (congrArg I.inv.hom hI)
theorem physical_positive_chart_congr {Y E : Type} [TopologicalSpace Y] [T1Space Y]
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
 (n : ℕ) (e f : OpenPartialHomeomorph Y E) (same : e = f) (p : Y)
 (hp : p ∈ e.source) (hq : p ∈ f.source)
 (a : integralLocalHomology n p) (μ : integralLocalHomology n (0:E))
 (h : physicalChartToZero n e p hp a = μ) :
 physicalChartToZero n f p hq a = μ := by
 subst f
 exact h

#print axioms physical_inverse_of_coordinate
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sphere
