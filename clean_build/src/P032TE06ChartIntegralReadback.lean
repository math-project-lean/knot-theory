import P032TE06ChartProductClasses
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

theorem originalProductRead_integral_factor (e : OpenPartialHomeomorph X (V 2))
    (f : OpenPartialHomeomorph Y (V 2)) (p : X) (q : Y)
    (hp : p ∈ e.source) (hq : q ∈ f.source) (r : ℕ)
    (z : integralLocalHomology r (originalChartSourcePoint e p hp,originalChartSourcePoint f q hq)) :
    integralRelativeHomologyMap r (originalProductSourceRead e f p q).hom
      (originalProductSourceRead_avoids e f p q hp hq) z =
    integralRelativeHomologyMap r originalBlockSplit.hom originalBlockSplit_avoids
      (physicalChartToZero r (originalProductChart e f) (p,q)
        (originalProductChart_mem e f p q hp hq)
        (integralRelativeHomologyMap r (originalProductSourceInclusion e f).hom
          (originalProductSourceInclusion_avoids e f p q hp hq) z)) := by
  let G := physicalChartReadMap (originalProductChart e f) (originalProductSourceInclusion e f).hom
    (fun z => originalProductChart_mem e f z.1.val z.2.val z.1.property z.2.property) (p,q)
  have hG := physicalRead_avoids (originalProductChart e f) (originalProductSourceInclusion e f).hom
    (fun z => originalProductChart_mem e f z.1.val z.2.val z.1.property z.2.property)
    (p,q) (originalProductChart_mem e f p q hp hq) (originalProductSourceInclusion_avoids e f p q hp hq)
  have hc : integralRelativeHomologyMap r (originalProductSourceRead e f p q).hom
      (originalProductSourceRead_avoids e f p q hp hq) =
      integralRelativeHomologyMap r (originalBlockSplit.hom.comp G)
        (originalBlockSplit_avoids.comp hG) := by
    congr 1
    exact originalProductRead_split e f p q
  have h := physicalRead_push_class r (originalProductChart e f) (originalProductSourceInclusion e f).hom
    (fun z => originalProductChart_mem e f z.1.val z.2.val z.1.property z.2.property)
    (p,q) (originalProductChart_mem e f p q hp hq) (originalProductSourceInclusion_avoids e f p q hp hq) z
  rw [hc]
  have hmap := LinearMap.congr_fun (integralRelativeHomologyMap_comp r G originalBlockSplit.hom
    hG originalBlockSplit_avoids) z
  have hpoint := congrArg (fun w : integralLocalHomology r (0 : V 4) =>
    integralRelativeHomologyMap r originalBlockSplit.hom originalBlockSplit_avoids w) h.symm
  exact hmap.trans hpoint

theorem originalProductIntegralPreimage_exists (e : OpenPartialHomeomorph X (V 2))
    (f : OpenPartialHomeomorph Y (V 2)) (p : X) (q : Y)
    (hp : p ∈ e.source) (hq : q ∈ f.source) (r : ℕ)
    (a : integralLocalHomology r (p,q)) :
    ∃ z : integralLocalHomology r (originalChartSourcePoint e p hp,originalChartSourcePoint f q hq),
      integralRelativeHomologyMap r (originalProductSourceInclusion e f).hom
        (originalProductSourceInclusion_avoids e f p q hp hq) z = a ∧
      integralRelativeHomologyMap r (originalProductSourceRead e f p q).hom
        (originalProductSourceRead_avoids e f p q hp hq) z =
      integralRelativeHomologyMap r originalBlockSplit.hom originalBlockSplit_avoids
        (physicalChartToZero r (originalProductChart e f) (p,q)
          (originalProductChart_mem e f p q hp hq) a) := by
  obtain ⟨z,hz⟩ := originalProductInclusion_integral_surjective e f p q hp hq r a
  refine ⟨z,hz,?_⟩
  have h := originalProductRead_integral_factor e f p q hp hq r z
  have hv := congrArg (fun t : integralLocalHomology r (p,q) =>
    integralRelativeHomologyMap r originalBlockSplit.hom originalBlockSplit_avoids
      (physicalChartToZero r (originalProductChart e f) (p,q)
        (originalProductChart_mem e f p q hp hq) t)) hz
  exact h.trans hv

#print axioms originalProductRead_integral_factor
#print axioms originalProductIntegralPreimage_exists
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
