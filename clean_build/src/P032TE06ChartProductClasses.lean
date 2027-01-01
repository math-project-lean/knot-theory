import P032TE06ChartFactorClasses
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

theorem originalProductSourceInclusion_avoids (e : OpenPartialHomeomorph X (V 2))
    (f : OpenPartialHomeomorph Y (V 2)) (p : X) (q : Y)
    (hp : p ∈ e.source) (hq : q ∈ f.source) :
    MapsTo (originalProductSourceInclusion e f)
      ({(originalChartSourcePoint e p hp,originalChartSourcePoint f q hq)}ᶜ) ({(p,q)}ᶜ) :=
  originalProductMap_avoids _ _ _ _ _ _
    (originalChartInclusion_avoids e p hp) (originalChartInclusion_avoids f q hq)

def originalProductSourceRead (e : OpenPartialHomeomorph X (V 2))
    (f : OpenPartialHomeomorph Y (V 2)) (p : X) (q : Y) :=
  actualProductMap (originalChartRead e p) (originalChartRead f q)

theorem originalProductSourceRead_avoids (e : OpenPartialHomeomorph X (V 2))
    (f : OpenPartialHomeomorph Y (V 2)) (p : X) (q : Y)
    (hp : p ∈ e.source) (hq : q ∈ f.source) :
    MapsTo (originalProductSourceRead e f p q)
      ({(originalChartSourcePoint e p hp,originalChartSourcePoint f q hq)}ᶜ)
      ({((0 : V 2),(0 : V 2))}ᶜ) :=
  originalProductMap_avoids _ _ _ _ _ _
    (originalChartRead_avoids e p hp) (originalChartRead_avoids f q hq)

theorem originalProductInclusion_integral_surjective
    (e : OpenPartialHomeomorph X (V 2))
    (f : OpenPartialHomeomorph Y (V 2)) (p : X) (q : Y)
    (hp : p ∈ e.source) (hq : q ∈ f.source) (r : ℕ) :
    Function.Surjective (integralRelativeHomologyMap r (originalProductSourceInclusion e f).hom
      (originalProductSourceInclusion_avoids e f p q hp hq)) := by
  rw [← originalProductNeighborhoodIso_hom e f p q hp hq r]
  exact P032ModuleIso.hom_surjective (originalProductNeighborhoodIso e f p q hp hq r)


end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
