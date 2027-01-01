import P032TE06ChartSourceMatching
import P032TE06ChartAmbientMatching
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory DifferentialGeometry.Topology Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW PD04 PD05 PD06 DG01 DG01.RationalCap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]

/-- The original two-square product is determined by actual physical-chart
readbacks.  All three input classes are free variables in this calculation. -/
theorem original_chart_product_of_normalizations
    (e : OpenPartialHomeomorph X (V 2)) (f : OpenPartialHomeomorph Y (V 2))
    (p : X) (q : Y) (hp : p ∈ e.source) (hq : q ∈ f.source)
    (a0 : integralLocalHomology 2 p) (b0 : integralLocalHomology 2 q)
    (c0 : integralLocalHomology 4 (p,q))
    (ha : physicalChartToZero 2 e p hp a0 = literalPlaneTwo)
    (hb : physicalChartToZero 2 f q hq b0 = literalPlaneTwo)
    (hc : physicalChartToZero 4 (originalProductChart e f) (p,q)
      (originalProductChart_mem e f p q hp hq) c0 = literalFourClass) :
    originalLocalProduct (TopCat.of X) (TopCat.of Y) p q
      (originalPointFromInteger (TopCat.of X) p 2 a0)
      (originalPointFromInteger (TopCat.of Y) q 2 b0) =
    originalPointFromInteger (actualProduct (TopCat.of X) (TopCat.of Y)) (p,q) 4 c0 := by
  obtain ⟨A,hA,hAR⟩ := originalChartIntegralPreimage_exists e p hp 2 a0
  obtain ⟨B,hB,hBR⟩ := originalChartIntegralPreimage_exists f q hq 2 b0
  obtain ⟨C,hC,hCR⟩ := originalProductIntegralPreimage_exists e f p q hp hq 4 c0
  have hAR0 := hAR.trans ha
  have hBR0 := hBR.trans hb
  have hN := congrArg (fun z : integralLocalHomology 4 (0 : V 4) =>
    integralRelativeHomologyMap 4 originalBlockSplit.hom originalBlockSplit_avoids z) hc
  have hCR0 := hCR.trans hN
  have hsource := original_chart_source_product_of_reads e f p q hp hq A B C hAR0 hBR0 hCR0
  exact original_chart_ambient_matching_of_lifts e f p q hp hq A B C a0 b0 c0 hA hB hC hsource

#print axioms original_chart_product_of_normalizations
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
