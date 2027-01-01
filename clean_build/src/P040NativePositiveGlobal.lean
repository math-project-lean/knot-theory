import P040SphereChartCoordinates
import P040ExplicitChartNorms
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 6000
open Set CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sphere
open PD04 PD05 DG01 DG01.RationalCap
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Handoff20261011 TargetLinkingGaussMap
open IntegralHurewiczChartCoherence IntegralHurewiczSphereChartCoherence
open IntegralHurewiczSphereEquator IntegralHurewiczSphereLocalOrientation IntegralHurewiczSphereOutwardAtlas

theorem physical_global_of_native_positive {Y E : Type} [TopologicalSpace Y] [T2Space Y] [T1Space Y]
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
 [N : NormedSpace ℝ E] [ProperSpace E]
 (k : ℕ) (e : OpenPartialHomeomorph Y E) (p : Y) (hp : p ∈ e.source)
 (a : integralSingularHomology k Y) (μ : integralLocalHomology k (0:E))
 (h : chartZeroImageZ k e p hp a = μ) :
 physicalChartToZero k e p hp (integralAbsoluteToRelative k ({p}ᶜ) a) = μ := by
 have hz : physicalChartToZero k e p hp (integralAbsoluteToRelative k ({p}ᶜ) a) =
   chartZeroImageZ k e p hp a := by
  rw [physicalChartToZero_readback]
  unfold chartZeroImageZ chartLocalImageZ shiftZ
  congr 2
  apply ContinuousMap.ext
  intro v
  change v + (0 - e p) = v - e p
  simp [sub_eq_add_neg]
 exact hz.trans h

#print axioms physical_global_of_native_positive

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sphere
