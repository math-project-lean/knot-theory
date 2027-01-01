import P032TE06ChartNormalizationMatching
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05OriginalTwoPhysicalFiniteReadback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05OriginalFourPhysicalLeafReadback

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory DifferentialGeometry.Topology Set

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW PD04 PD05 PD06 DG01 DG01.RationalCap

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [T2Space X] [T2Space Y]

/-- The actual point-complement cross product commutes with the original
physical chart normalization, including its literal fixed positive four-cube. -/
theorem original_chart_product_normalization
    (e : OpenPartialHomeomorph X (V 2)) (f : OpenPartialHomeomorph Y (V 2))
    (p : X) (q : Y) (hp : p ∈ e.source) (hq : q ∈ f.source) :
    originalLocalProduct (TopCat.of X) (TopCat.of Y) p q
      (originalPointFromInteger (TopCat.of X) p 2
        ((actualPhysicalChartNormalizingIso 2 e p hp).inv.hom literalPlaneTwo))
      (originalPointFromInteger (TopCat.of Y) q 2
        ((actualPhysicalChartNormalizingIso 2 f q hq).inv.hom literalPlaneTwo)) =
    originalPointFromInteger (actualProduct (TopCat.of X) (TopCat.of Y)) (p,q) 4
      ((actualPhysicalChartNormalizingIso 4 (originalProductChart e f) (p,q)
        (originalProductChart_mem e f p q hp hq)).inv.hom literalFourClass) := by
  exact original_chart_product_of_normalizations e f p q hp hq
    ((actualPhysicalChartNormalizingIso 2 e p hp).inv.hom literalPlaneTwo)
    ((actualPhysicalChartNormalizingIso 2 f q hq).inv.hom literalPlaneTwo)
    ((actualPhysicalChartNormalizingIso 4 (originalProductChart e f) (p,q)
      (originalProductChart_mem e f p q hp hq)).inv.hom literalFourClass)
    (originalChartNormalizer_inverse_read e p hp 2 literalPlaneTwo)
    (originalChartNormalizer_inverse_read f q hq 2 literalPlaneTwo)
    (originalChartNormalizer_inverse_read (originalProductChart e f) (p,q)
      (originalProductChart_mem e f p q hp hq) 4 literalFourClass)


abbrev originalProductChartFamily (a : X → OpenPartialHomeomorph X (V 2))
    (b : Y → OpenPartialHomeomorph Y (V 2)) (p : X × Y) :
    OpenPartialHomeomorph (X × Y) (V 4) := originalProductChart (a p.1) (b p.2)

theorem originalProductChartFamily_source (a : X → OpenPartialHomeomorph X (V 2))
    (b : Y → OpenPartialHomeomorph Y (V 2))
    (ac : ∀ p, p ∈ (a p).source) (bc : ∀ q, q ∈ (b q).source) (p : X × Y) :
    p ∈ (originalProductChartFamily a b p).source :=
  originalProductChart_mem (a p.1) (b p.2) p.1 p.2 (ac p.1) (bc p.2)

#print axioms original_chart_product_normalization
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
