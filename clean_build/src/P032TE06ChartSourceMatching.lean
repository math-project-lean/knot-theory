import P032TE06ChartIntegralClasses

/- The actual source comparison is kept separate from chart-normalizer inverses. -/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory DifferentialGeometry.Topology Set

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW PD04 PD05 PD06 DG01 DG01.RationalCap

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [T2Space X] [T2Space Y]

/-- A source-only comparison.  The hypotheses read A and B as the fixed
positive two-cube, and C as the fixed positive four-cube in block coordinates.
Integral injectivity of the actual product read map then gives equality of the
original rational local product and the rationalization of C. -/
theorem original_chart_source_product_of_reads
    (e : OpenPartialHomeomorph X (V 2))
    (f : OpenPartialHomeomorph Y (V 2))
    (p : X) (q : Y) (hp : p ∈ e.source) (hq : q ∈ f.source)
    (A : integralLocalHomology (X := e.source) 2
      (originalChartSourcePoint e p hp))
    (B : integralLocalHomology (X := f.source) 2
      (originalChartSourcePoint f q hq))
    (C : integralLocalHomology (X := e.source × f.source) 4
      (originalChartSourcePoint e p hp, originalChartSourcePoint f q hq))
    (hAR0 : integralRelativeHomologyMap (X := e.source) (Y := V 2) 2
      (originalChartRead e p).hom (originalChartRead_avoids e p hp) A =
        literalPlaneTwo)
    (hBR0 : integralRelativeHomologyMap (X := f.source) (Y := V 2) 2
      (originalChartRead f q).hom (originalChartRead_avoids f q hq) B =
        literalPlaneTwo)
    (hCR0 : integralRelativeHomologyMap
      (X := e.source × f.source) (Y := V 2 × V 2) 4
      (originalProductSourceRead e f p q).hom
      (originalProductSourceRead_avoids e f p q hp hq) C =
        integralRelativeHomologyMap (X := V 4) (Y := V 2 × V 2) 4
          originalBlockSplit.hom originalBlockSplit_avoids literalFourClass) :
    originalLocalProduct (originalChartSourceTop e) (originalChartSourceTop f)
      (originalChartSourcePoint e p hp) (originalChartSourcePoint f q hq)
      (originalPointFromInteger (originalChartSourceTop e)
        (originalChartSourcePoint e p hp) 2 A)
      (originalPointFromInteger (originalChartSourceTop f)
        (originalChartSourcePoint f q hq) 2 B) =
    originalPointFromInteger
      (actualProduct (originalChartSourceTop e) (originalChartSourceTop f))
      (originalChartSourcePoint e p hp, originalChartSourcePoint f q hq) 4 C := by
  let U := originalChartSourceTop e
  let V₀ := originalChartSourceTop f
  let u := originalChartSourcePoint e p hp
  let v := originalChartSourcePoint f q hq
  let R := originalProductSourceRead e f p q
  let hR := originalProductSourceRead_avoids e f p q hp hq
  let RF := HomologicalComplex.homologyMap
    (originalPunctureMap (X := actualProduct U V₀)
      (Y := actualProduct originalPlaneTop originalPlaneTop)
      (u,v) ((0 : V 2),(0 : V 2)) R hR) 4
  have leftRead : RF (originalLocalProduct U V₀ u v
      (originalPointFromInteger U u 2 A)
      (originalPointFromInteger V₀ v 2 B)) = originalFourPositiveClass := by
    change HomologicalComplex.homologyMap
      (originalPunctureMap (X := actualProduct U V₀)
        (Y := actualProduct originalPlaneTop originalPlaneTop)
        (u,v) ((0 : V 2),(0 : V 2))
        (actualProductMap (originalChartRead e p) (originalChartRead f q))
        (originalProductMap_avoids u v (0 : V 2) (0 : V 2)
          (originalChartRead e p) (originalChartRead f q)
          (originalChartRead_avoids e p hp) (originalChartRead_avoids f q hq))) 4
      (originalLocalProduct U V₀ u v
        (originalPointFromInteger U u 2 A)
        (originalPointFromInteger V₀ v 2 B)) = originalFourPositiveClass
    have hn := originalLocalProduct_natural (X := U) (Y := V₀)
      (U := originalPlaneTop) (V := originalPlaneTop)
      u v (0 : V 2) (0 : V 2)
      (originalChartRead e p) (originalChartRead f q)
      (originalChartRead_avoids e p hp) (originalChartRead_avoids f q hq)
      (originalPointFromInteger U u 2 A)
      (originalPointFromInteger V₀ v 2 B)
    have hRA := originalPointFromInteger_natural (X := U) (Y := originalPlaneTop)
      u (0 : V 2) (originalChartRead e p) (originalChartRead_avoids e p hp) 2 A
    have hRB := originalPointFromInteger_natural (X := V₀) (Y := originalPlaneTop)
      v (0 : V 2) (originalChartRead f q) (originalChartRead_avoids f q hq) 2 B
    have hAq := congrArg (fun z : integralLocalHomology (X := V 2) 2 (0 : V 2) =>
      originalPointFromInteger originalPlaneTop (0 : V 2) 2 z) hAR0
    have hBq := congrArg (fun z : integralLocalHomology (X := V 2) 2 (0 : V 2) =>
      originalPointFromInteger originalPlaneTop (0 : V 2) 2 z) hBR0
    have ra := hRA.trans hAq
    have rb := hRB.trans hBq
    have rr := congrArg₂
      (originalLocalProduct originalPlaneTop originalPlaneTop (0 : V 2) (0 : V 2))
      ra rb
    exact hn.trans (rr.trans original_positive_squares_product_is_fixed_four_cube)
  have rightRead : RF (originalPointFromInteger (actualProduct U V₀) (u,v) 4 C) =
      originalFourPositiveClass := by
    have h := originalPointFromInteger_natural (X := actualProduct U V₀)
      (Y := actualProduct originalPlaneTop originalPlaneTop)
      (u,v) ((0 : V 2),(0 : V 2)) R hR 4 C
    have hb := originalPointFromInteger_natural (X := originalFourTop)
      (Y := actualProduct originalPlaneTop originalPlaneTop)
      (0 : V 4) ((0 : V 2),(0 : V 2))
      originalBlockSplit originalBlockSplit_avoids 4 literalFourClass
    have hm := congrArg
      (fun z : integralLocalHomology (X := V 2 × V 2) 4 ((0 : V 2),(0 : V 2)) =>
        originalPointFromInteger (actualProduct originalPlaneTop originalPlaneTop)
          ((0 : V 2),(0 : V 2)) 4 z) hCR0
    exact (h.trans hm).trans hb.symm
  exact originalPunctureMap_injective_of_integral
    (X := actualProduct U V₀) (Y := actualProduct originalPlaneTop originalPlaneTop)
    (u,v) ((0 : V 2),(0 : V 2)) R hR 4
    (originalProductRead_integral_injective e f p q hp hq 4)
    (leftRead.trans rightRead.symm)

#print axioms original_chart_source_product_of_reads
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
