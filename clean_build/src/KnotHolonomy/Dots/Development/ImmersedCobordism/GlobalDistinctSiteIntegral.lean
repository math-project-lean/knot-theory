import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalNativeIntegrabilityEquivalence

/-! # Actual globally integrable distinct-site exterior products -/
noncomputable section
open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold ENNReal
set_option maxHeartbeats 900000
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

def globalSiteCompactProduct (d : ImmersedDisk K) (i j : ActualDoublePoint d) : GlobalBlowupFourForm d :=
  fun q => realTwoFormWedge (globalSiteCompactTwoForm d i q) (globalSiteCompactTwoForm d j q)

theorem globalSiteCompactProduct_distinct (d : ImmersedDisk K) (i j : ActualDoublePoint d) (hij : i ≠ j)
    (q : GlobalBlowup d) : globalSiteCompactProduct d i j q = 0 :=
  globalSiteCompactTwoForm_wedge_distinct d i j hij q

theorem globalSiteCompactProduct_distinct_ratio (d : ImmersedDisk K) (i j : ActualDoublePoint d) (hij : i ≠ j) :
    (fun q => globalBlowupFourFormRatio d q (globalSiteCompactProduct d i j q)) = fun _ => 0 := by
  funext q
  rw [globalSiteCompactProduct_distinct d i j hij q, globalBlowupFourFormRatio_zero]

/-- This is a genuine four-form integral on the actual global quotient, with actual integrability. -/
theorem globalSiteCompactProduct_distinct_integral (d : ImmersedDisk K) (i j : ActualDoublePoint d) (hij : i ≠ j) :
    GlobalFourFormIntegrable d (globalSiteCompactProduct d i j) ∧
      globalBlowupIntrinsicIntegral d (globalSiteCompactProduct d i j) = 0 := by
  constructor
  · unfold GlobalFourFormIntegrable
    rw [globalSiteCompactProduct_distinct_ratio d i j hij]
    exact integrable_zero _ _ _
  · unfold globalBlowupIntrinsicIntegral
    rw [globalSiteCompactProduct_distinct_ratio d i j hij]
    exact integral_zero _ _

end KnotHolonomy.Dots.Development.ImmersedCobordism
