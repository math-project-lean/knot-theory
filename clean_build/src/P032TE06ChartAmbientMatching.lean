import P032TE06ChartIntegralClasses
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

theorem original_chart_ambient_matching_of_lifts
    (e : OpenPartialHomeomorph X (V 2)) (f : OpenPartialHomeomorph Y (V 2))
    (p : X) (q : Y) (hp : p ∈ e.source) (hq : q ∈ f.source)
    (A : integralLocalHomology 2 (originalChartSourcePoint e p hp))
    (B : integralLocalHomology 2 (originalChartSourcePoint f q hq))
    (C : integralLocalHomology 4 (originalChartSourcePoint e p hp, originalChartSourcePoint f q hq))
    (a0 : integralLocalHomology 2 p) (b0 : integralLocalHomology 2 q)
    (c0 : integralLocalHomology 4 (p,q))
    (hA : integralRelativeHomologyMap 2 (originalChartInclusion e).hom
      (originalChartInclusion_avoids e p hp) A = a0)
    (hB : integralRelativeHomologyMap 2 (originalChartInclusion f).hom
      (originalChartInclusion_avoids f q hq) B = b0)
    (hC : integralRelativeHomologyMap 4 (originalProductSourceInclusion e f).hom
      (originalProductSourceInclusion_avoids e f p q hp hq) C = c0)
    (hsame : originalLocalProduct (originalChartSourceTop e) (originalChartSourceTop f)
      (originalChartSourcePoint e p hp) (originalChartSourcePoint f q hq)
      (originalPointFromInteger (originalChartSourceTop e) (originalChartSourcePoint e p hp) 2 A)
      (originalPointFromInteger (originalChartSourceTop f) (originalChartSourcePoint f q hq) 2 B) =
      originalPointFromInteger (actualProduct (originalChartSourceTop e) (originalChartSourceTop f))
        (originalChartSourcePoint e p hp,originalChartSourcePoint f q hq) 4 C) :
    originalLocalProduct (TopCat.of X) (TopCat.of Y) p q
      (originalPointFromInteger (TopCat.of X) p 2 a0)
      (originalPointFromInteger (TopCat.of Y) q 2 b0) =
    originalPointFromInteger (actualProduct (TopCat.of X) (TopCat.of Y)) (p,q) 4 c0 := by
  let U := originalChartSourceTop e
  let V₀ := originalChartSourceTop f
  let u := originalChartSourcePoint e p hp
  let v := originalChartSourcePoint f q hq
  have h := congrArg (fun z : (originalPunctureRelative (actualProduct U V₀) (u,v)).homology 4 =>
    HomologicalComplex.homologyMap
      (originalPunctureMap (X := actualProduct U V₀) (Y := actualProduct (TopCat.of X) (TopCat.of Y))
        (u,v) (p,q) (originalProductSourceInclusion e f)
        (originalProductSourceInclusion_avoids e f p q hp hq)) 4 z) hsame
  change HomologicalComplex.homologyMap
    (originalPunctureMap (X := actualProduct U V₀) (Y := actualProduct (TopCat.of X) (TopCat.of Y))
      (u,v) (p,q) (actualProductMap (originalChartInclusion e) (originalChartInclusion f))
      (originalProductMap_avoids u v p q (originalChartInclusion e) (originalChartInclusion f)
        (originalChartInclusion_avoids e p hp) (originalChartInclusion_avoids f q hq))) 4
    (originalLocalProduct U V₀ u v (originalPointFromInteger U u 2 A)
      (originalPointFromInteger V₀ v 2 B)) =
    HomologicalComplex.homologyMap
      (originalPunctureMap (X := actualProduct U V₀) (Y := actualProduct (TopCat.of X) (TopCat.of Y))
        (u,v) (p,q) (originalProductSourceInclusion e f)
        (originalProductSourceInclusion_avoids e f p q hp hq)) 4
      (originalPointFromInteger (actualProduct U V₀) (u,v) 4 C) at h
  have hn := originalLocalProduct_natural (X := U) (Y := V₀)
    (U := TopCat.of X) (V := TopCat.of Y) u v p q
    (originalChartInclusion e) (originalChartInclusion f)
    (originalChartInclusion_avoids e p hp) (originalChartInclusion_avoids f q hq)
    (originalPointFromInteger U u 2 A) (originalPointFromInteger V₀ v 2 B)
  have hpush := hn.symm.trans h
  have hIA := originalPointFromInteger_natural (X := U) (Y := TopCat.of X)
    u p (originalChartInclusion e) (originalChartInclusion_avoids e p hp) 2 A
  have hIB := originalPointFromInteger_natural (X := V₀) (Y := TopCat.of Y)
    v q (originalChartInclusion f) (originalChartInclusion_avoids f q hq) 2 B
  have hIC := originalPointFromInteger_natural (X := actualProduct U V₀)
    (Y := actualProduct (TopCat.of X) (TopCat.of Y))
    (u,v) (p,q) (originalProductSourceInclusion e f)
    (originalProductSourceInclusion_avoids e f p q hp hq) 4 C
  have haQ := congrArg (fun z : integralLocalHomology 2 p =>
    originalPointFromInteger (TopCat.of X) p 2 z) hA
  have hbQ := congrArg (fun z : integralLocalHomology 2 q =>
    originalPointFromInteger (TopCat.of Y) q 2 z) hB
  have hcQ := congrArg (fun z : integralLocalHomology 4 (p,q) =>
    originalPointFromInteger (actualProduct (TopCat.of X) (TopCat.of Y)) (p,q) 4 z) hC
  have pa := hIA.trans haQ
  have pb := hIB.trans hbQ
  have pc := hIC.trans hcQ
  have pp := congrArg₂ (originalLocalProduct (TopCat.of X) (TopCat.of Y) p q) pa pb
  have hh := hpush.trans pc
  exact pp.symm.trans hh
#print axioms original_chart_ambient_matching_of_lifts
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
